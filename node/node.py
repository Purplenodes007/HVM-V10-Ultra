import os
import hmac
import time
import socket
import shutil
import shlex
import subprocess
import urllib.request
import tempfile
import datetime
import sys
from pathlib import Path
from functools import wraps

import psutil
from flask import Flask, request, jsonify, send_file

APP_VERSION = "10.0.0"
API_KEY = os.environ.get("HVM_NODE_API_KEY", "")
PORT = int(os.environ.get("HVM_NODE_PORT", "8081"))
TRANSFER_DIR = Path("/var/tmp/hvm-transfer").resolve()

app = Flask(__name__)
app.config["MAX_CONTENT_LENGTH"] = 20 * 1024 * 1024 * 1024

if not API_KEY or len(API_KEY) < 40:
    raise RuntimeError("HVM_NODE_API_KEY missing or too short")

def detect_runtime():
    """Detect the actual LXD/Incus CLI, never classic LXC.

    Snap LXD must be checked before PATH's `lxc`, because Ubuntu can have
    /usr/sbin/lxc (classic LXC) alongside /snap/bin/lxc (LXD client).
    """
    incus_bin = shutil.which("incus")
    if incus_bin:
        return "incus", incus_bin

    snap_bin = shutil.which("snap") or (
        "/usr/bin/snap" if Path("/usr/bin/snap").exists() else None
    )

    if snap_bin:
        try:
            result = subprocess.run(
                [snap_bin, "list", "lxd"],
                capture_output=True,
                text=True,
                timeout=10
            )
            if result.returncode == 0 and Path("/snap/bin/lxc").exists():
                return "lxd", "/snap/bin/lxc"
        except (subprocess.TimeoutExpired, OSError):
            pass

    # Support non-Snap LXD installations, but reject classic LXC.
    candidate = shutil.which("lxc")
    if candidate:
        try:
            result = subprocess.run(
                [candidate, "info"],
                capture_output=True,
                text=True,
                timeout=8
            )
            if result.returncode == 0:
                return "lxd", candidate
        except (subprocess.TimeoutExpired, OSError):
            pass

    return None, None

RUNTIME, RUNTIME_BIN = detect_runtime()

def run_command(command, timeout=30):
    timeout = max(1, min(int(timeout), 21600))
    try:
        result = subprocess.run(
            ["/bin/bash", "-lc", command],
            capture_output=True,
            text=True,
            timeout=timeout
        )
        return {
            "stdout": result.stdout.strip(),
            "stderr": result.stderr.strip(),
            "returncode": result.returncode
        }
    except subprocess.TimeoutExpired:
        return {
            "stdout": "",
            "stderr": f"Command timed out after {timeout} seconds",
            "returncode": 124
        }
    except Exception as exc:
        return {"stdout": "", "stderr": str(exc), "returncode": 1}

def authenticated(func):
    @wraps(func)
    def wrapper(*args, **kwargs):
        supplied = request.headers.get("X-API-Key", "")
        if not hmac.compare_digest(supplied, API_KEY):
            return jsonify({"success": False, "error": "Unauthorized"}), 401
        return func(*args, **kwargs)
    return wrapper

def container_command(container, command, timeout=20):
    if not RUNTIME:
        raise RuntimeError("Neither LXC nor Incus is installed")

    if not container or len(container) > 128:
        raise ValueError("Invalid container name")

    if not all(c.isalnum() or c in "._-" for c in container):
        raise ValueError("Invalid container name")

    safe_name = shlex.quote(container)
    result = run_command(
        f"{RUNTIME_BIN} exec {safe_name} -- bash -lc {shlex.quote(command)}",
        timeout
    )
    if result["returncode"] != 0:
        raise RuntimeError(result["stderr"] or "Container command failed")
    return result["stdout"]

@app.get("/api/health")
def health():
    return jsonify({"status": "ok", "service": "HVM Node Agent"})

@app.get("/api/ping")
@authenticated
def ping():
    return jsonify({
        "success": True,
        "status": "online",
        "hostname": socket.gethostname(),
        "time": time.time()
    })

@app.get("/api/info")
@authenticated
def info():
    return jsonify({
        "success": True,
        "version": APP_VERSION,
        "python_version": os.sys.version,
        "hostname": socket.gethostname(),
        "runtime": RUNTIME or "not-installed",
        "runtime_binary": RUNTIME_BIN or None,
        "features": [
            "file_transfer",
            "host_exec",
            "container_stats",
            "container_control",
            "lxd",
            "incus"
        ]
    })


@app.post("/api/update")
@authenticated
def update_agent():
    """Safely update this Node Agent from the official HVM repository."""
    source_url = (
        "https://raw.githubusercontent.com/"
        "Purplenodes007/HVM-V10-Ultra/main/node/node.py"
    )
    current_file = Path(__file__).resolve()
    temp_file = None

    try:
        req = urllib.request.Request(
            source_url,
            headers={"User-Agent": "HVM-Node-Updater"}
        )
        with urllib.request.urlopen(req, timeout=30) as response:
            source = response.read(5 * 1024 * 1024 + 1)

        if not source or len(source) > 5 * 1024 * 1024:
            raise RuntimeError("Downloaded source is empty or too large")

        source_text = source.decode("utf-8")
        compile(source_text, str(current_file), "exec")

        backup_dir = Path("/var/backups/hvm-node")
        backup_dir.mkdir(parents=True, exist_ok=True)
        stamp = datetime.datetime.now().strftime("%Y%m%d-%H%M%S")
        backup_file = backup_dir / f"node.py-{stamp}.bak"
        shutil.copy2(current_file, backup_file)

        fd, temp_name = tempfile.mkstemp(
            prefix=".node-update-",
            suffix=".py",
            dir=str(current_file.parent)
        )
        temp_file = Path(temp_name)

        with os.fdopen(fd, "wb") as handle:
            handle.write(source)
            handle.flush()
            os.fsync(handle.fileno())

        os.chmod(temp_file, current_file.stat().st_mode)
        os.replace(temp_file, current_file)
        temp_file = None

        subprocess.Popen(
            [
                "/bin/bash", "-c",
                "sleep 3; systemctl restart hvm-node"
            ],
            stdin=subprocess.DEVNULL,
            stdout=subprocess.DEVNULL,
            stderr=subprocess.DEVNULL,
            start_new_session=True
        )

        return jsonify({
            "success": True,
            "message": "Node Agent updated; restart scheduled.",
            "backup": str(backup_file)
        }), 200

    except Exception as exc:
        if temp_file:
            try:
                temp_file.unlink(missing_ok=True)
            except OSError:
                pass
        return jsonify({
            "success": False,
            "error": str(exc)
        }), 500

@app.post("/api/execute")
@authenticated
def execute():
    data = request.get_json(silent=True) or {}
    command = data.get("command")
    if not isinstance(command, str) or not command.strip():
        return jsonify({"success": False, "stderr": "Missing command"}), 400

    result = run_command(command, data.get("timeout", 30))
    return jsonify({
        "success": result["returncode"] == 0,
        **result
    })

@app.post("/api/host_exec")
@authenticated
def host_exec():
    data = request.get_json(silent=True) or {}
    command = data.get("cmd")

    if not isinstance(command, str) or not command.strip():
        return jsonify({"error": "Missing command"}), 400

    return jsonify(run_command(command, data.get("timeout", 120)))

@app.get("/api/host/stats")
@authenticated
def host_stats():
    ram = psutil.virtual_memory()
    disk = psutil.disk_usage("/")
    boot = psutil.boot_time()

    return jsonify({
        "cpu": psutil.cpu_percent(interval=0.3),
        "cpu_cores": psutil.cpu_count(logical=True) or 1,
        "ram": {
            "total": round(ram.total / 1024 / 1024),
            "used": round(ram.used / 1024 / 1024),
            "free": round(ram.available / 1024 / 1024),
            "percent": ram.percent
        },
        "disk": {
            "total_gb": round(disk.total / 1024**3, 2),
            "used": round(disk.used / 1024**3, 2),
            "free": round(disk.free / 1024**3, 2),
            "percent": f"{disk.percent}%"
        },
        "uptime": int(time.time() - boot)
    })

@app.post("/api/container/stats")
@authenticated
def container_stats():
    data = request.get_json(silent=True) or {}
    name = data.get("container")

    try:
        if not RUNTIME:
            return jsonify({"status": "error", "error": "LXC or Incus is not installed"}), 503
        if not isinstance(name, str) or not name or len(name) > 128 or not all(c.isalnum() or c in "._-" for c in name):
            return jsonify({"status": "error", "error": "Invalid container name"}), 400
        safe_name = shlex.quote(name)
        state = run_command(
            f"{RUNTIME_BIN} info {safe_name}",
            15
        )
        if state["returncode"] != 0:
            return jsonify({"status": "stopped", "cpu": 0}), 200

        memory = container_command(name, "free -b | awk '/Mem:/ {print $2, $3}'")
        disk = container_command(name, "df -Pk / | awk 'NR==2 {print $2, $3, $5}'")
        uptime = container_command(name, "uptime -p 2>/dev/null || uptime")
        processes = container_command(name, "ps -e --no-headers | wc -l")

        mem_values = memory.split()
        disk_values = disk.split()

        total_mem = int(mem_values[0]) if len(mem_values) > 0 else 0
        used_mem = int(mem_values[1]) if len(mem_values) > 1 else 0
        total_disk = int(disk_values[0]) if len(disk_values) > 0 else 0
        used_disk = int(disk_values[1]) if len(disk_values) > 1 else 0
        disk_percent = disk_values[2] if len(disk_values) > 2 else "0%"

        return jsonify({
            "status": "running",
            "cpu": 0.0,
            "ram": {
                "used": round(used_mem / 1024 / 1024),
                "total": round(total_mem / 1024 / 1024),
                "percent": round(used_mem * 100 / total_mem, 1) if total_mem else 0
            },
            "disk": (
                f"{round(used_disk / 1024 / 1024)}M/"
                f"{round(total_disk / 1024 / 1024)}M ({disk_percent})"
            ),
            "uptime": uptime,
            "processes": int(processes.strip() or 0),
            "network": {},
            "load_average": dict(zip(("1min", "5min", "15min"), map(float, container_command(name, "cat /proc/loadavg").split()[:3])))
        })
    except Exception as exc:
        return jsonify({"status": "error", "error": str(exc)}), 500

@app.post("/api/container/<action>")
@authenticated
def container_control(action):
    if action not in ("start", "stop", "restart"):
        return jsonify({"success": False, "error": "Invalid action"}), 400

    data = request.get_json(silent=True) or {}
    name = data.get("container")

    if not RUNTIME:
        return jsonify({"success": False, "error": "LXC or Incus is not installed"}), 503
    if not isinstance(name, str) or not name or len(name) > 128 or not all(c.isalnum() or c in "._-" for c in name):
        return jsonify({"success": False, "error": "Invalid container name"}), 400

    result = run_command(
        f"{RUNTIME_BIN} {action} {shlex.quote(str(name))}",
        data.get("timeout", 60)
    )

    return jsonify({
        "success": result["returncode"] == 0,
        "error": result["stderr"] if result["returncode"] else None
    })

@app.get("/api/file/download")
@authenticated
def file_download():
    requested = request.args.get("path", "")
    if not requested:
        return jsonify({"error": "Missing path"}), 400

    try:
        path = Path(requested).resolve(strict=True)
        allowed_root = Path("/var/tmp").resolve()

        if not path.is_relative_to(allowed_root) or not path.is_file():
            return jsonify({"error": "Path not allowed"}), 403

        return send_file(path, as_attachment=True)
    except FileNotFoundError:
        return jsonify({"error": "File not found"}), 404
    except Exception as exc:
        return jsonify({"error": str(exc)}), 400

@app.post("/api/file/upload")
@authenticated
def file_upload():
    name = request.args.get("name", "")

    if not name or Path(name).name != name or name in (".", ".."):
        return jsonify({"success": False, "error": "Invalid filename"}), 400

    try:
        TRANSFER_DIR.mkdir(parents=True, exist_ok=True)
        destination = (TRANSFER_DIR / name).resolve()

        if destination.parent != TRANSFER_DIR:
            return jsonify({"success": False, "error": "Invalid destination"}), 403

        temporary = destination.with_name(destination.name + ".uploading")
        request.stream.read(0)

        with open(temporary, "wb") as output:
            shutil.copyfileobj(request.stream, output, length=1024 * 1024)

        os.replace(temporary, destination)

        return jsonify({"success": True, "path": str(destination)})
    except Exception as exc:
        return jsonify({"success": False, "error": str(exc)}), 500

if __name__ == "__main__":
    app.run(host="0.0.0.0", port=PORT, threaded=True)
