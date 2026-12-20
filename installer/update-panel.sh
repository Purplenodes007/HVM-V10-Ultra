#!/usr/bin/env bash
set -Eeuo pipefail

REPO_URL="https://github.com/Purplenodes007/HVM-V10-Ultra/archive/refs/heads/main.tar.gz"

if [[ "$EUID" -ne 0 ]]; then
    echo "Please run as root."
    exit 1
fi

# Detect the existing installation.
if [[ -d /root/hvm && -f /root/hvm/hvm.py ]] &&
   systemctl cat hvm.service >/dev/null 2>&1; then
    APP_DIR="/root/hvm"
    SERVICE="hvm"
    PYTHON_BIN="/usr/bin/python3"
elif [[ -d /opt/hvm-panel && -f /opt/hvm-panel/hvm.py ]] &&
     systemctl cat hvm-panel.service >/dev/null 2>&1; then
    APP_DIR="/opt/hvm-panel"
    SERVICE="hvm-panel"
    PYTHON_BIN="/opt/hvm-panel/venv/bin/python"
else
    echo "ERROR: Supported HVM Panel installation not found."
    exit 1
fi

if [[ ! -x "$PYTHON_BIN" ]]; then
    echo "ERROR: Python executable not found: $PYTHON_BIN"
    exit 1
fi

command -v curl >/dev/null
command -v tar >/dev/null

STAMP="$(date +%Y%m%d-%H%M%S)"
BACKUP_DIR="/var/backups/hvm-panel"
BACKUP_FILE="$BACKUP_DIR/panel-$STAMP.tar.gz"
DB_BACKUP="$BACKUP_DIR/database-$STAMP.db"
TMP_DIR="$(mktemp -d)"

mkdir -p "$BACKUP_DIR"
chmod 700 "$BACKUP_DIR"

cleanup() {
    rm -rf "$TMP_DIR"
}
trap cleanup EXIT

echo "======================================"
echo " HVM V10 ULTRA - PANEL + NODE UPDATE"
echo "======================================"
echo "Panel directory: $APP_DIR"
echo "Panel service:   $SERVICE"

echo
echo "[1/7] Downloading repository..."
curl -fL --retry 3 "$REPO_URL" -o "$TMP_DIR/repository.tar.gz"
mkdir "$TMP_DIR/source"
tar -xzf "$TMP_DIR/repository.tar.gz" -C "$TMP_DIR/source"

SOURCE_DIR="$TMP_DIR/source/HVM-V10-Ultra-main/panel"

for file in hvm.py api.py license_manager.py; do
    if [[ ! -f "$SOURCE_DIR/$file" ]]; then
        echo "ERROR: Missing downloaded file: $file"
        exit 1
    fi
done

echo
echo "[2/7] Validating downloaded Python files..."
"$PYTHON_BIN" -m py_compile \
    "$SOURCE_DIR/hvm.py" \
    "$SOURCE_DIR/api.py" \
    "$SOURCE_DIR/license_manager.py"

echo
echo "[3/7] Creating backups..."

# Backup application files, excluding live databases, logs and backup folders.
tar -czf "$BACKUP_FILE" \
    --exclude='hvm.db*' \
    --exclude='*.db' \
    --exclude='*.db-wal' \
    --exclude='*.db-shm' \
    --exclude='*.log' \
    --exclude='backups' \
    --exclude='.git' \
    --exclude='__pycache__' \
    -C "$(dirname "$APP_DIR")" "$(basename "$APP_DIR")"

# Discover the configured database path.
DB_PATH="$("$PYTHON_BIN" - "$APP_DIR" <<'PY'
import os, sys
app = sys.argv[1]
configured = os.environ.get("DATABASE_PATH", "hvm.db")
if not os.path.isabs(configured):
    configured = os.path.join(app, configured)
print(os.path.abspath(configured))
PY
)"

# Use SQLite's online backup API so WAL data is included.
if [[ -f "$DB_PATH" ]]; then
    "$PYTHON_BIN" - "$DB_PATH" "$DB_BACKUP" <<'PY'
import sqlite3, sys
source = sqlite3.connect(sys.argv[1])
destination = sqlite3.connect(sys.argv[2])
source.backup(destination)
destination.close()
source.close()
PY
    chmod 600 "$DB_BACKUP"
else
    echo "WARNING: Database file not found at $DB_PATH"
fi

chmod 600 "$BACKUP_FILE"
echo "Application backup: $BACKUP_FILE"
[[ ! -f "$DB_BACKUP" ]] || echo "Database backup:    $DB_BACKUP"

ROLLBACK_ENABLED=0

rollback() {
    ROLLBACK_ENABLED=0
    echo
    echo "ERROR: Panel update failed. Attempting rollback..."
    systemctl stop "$SERVICE" || true
    tar -xzf "$BACKUP_FILE" -C /

    if [[ -f "$DB_BACKUP" ]]; then
        cp -a "$DB_BACKUP" "$DB_PATH"
        rm -f "${DB_PATH}-wal" "${DB_PATH}-shm"
    fi

    systemctl restart "$SERVICE" || true
    echo "Rollback attempted. Check: journalctl -u $SERVICE -n 100"
}

handle_update_error() {
    local status=$?
    trap - ERR
    if [[ "$ROLLBACK_ENABLED" -eq 1 ]]; then
        rollback
    fi
    exit "$status"
}
trap handle_update_error ERR

ROLLBACK_ENABLED=1

echo
echo "[4/7] Stopping Panel..."
systemctl stop "$SERVICE"

echo
echo "[5/7] Installing Panel source files..."

install -m 644 "$SOURCE_DIR/hvm.py" "$APP_DIR/hvm.py"
install -m 644 "$SOURCE_DIR/api.py" "$APP_DIR/api.py"
install -m 644 "$SOURCE_DIR/license_manager.py" "$APP_DIR/license_manager.py"

# Update repository templates without deleting local custom files.
mkdir -p "$APP_DIR/templates"
if [[ -d "$SOURCE_DIR/templates" ]]; then
    cp -a "$SOURCE_DIR/templates/." "$APP_DIR/templates/"
fi

# Update static assets if the repository contains them.
if [[ -d "$SOURCE_DIR/static" ]]; then
    mkdir -p "$APP_DIR/static"
    cp -a "$SOURCE_DIR/static/." "$APP_DIR/static/"
fi

# Intentionally preserve production requirements.txt, environment,
# database, logs, backups, .git and local configuration files.

echo
echo "[6/7] Checking and restarting Panel..."

if ! "$PYTHON_BIN" -m py_compile \
    "$APP_DIR/hvm.py" "$APP_DIR/api.py" "$APP_DIR/license_manager.py"; then
    rollback
    exit 1
fi

if ! systemctl restart "$SERVICE"; then
    rollback
    exit 1
fi

PANEL_OK=0
for attempt in $(seq 1 30); do
    if systemctl is-active --quiet "$SERVICE" &&
       curl -fsS --max-time 3 http://127.0.0.1:5000/health >/dev/null; then
        PANEL_OK=1
        break
    fi
    sleep 2
done

if [[ "$PANEL_OK" -ne 1 ]]; then
    rollback
    exit 1
fi

ROLLBACK_ENABLED=0
echo "Panel update successful."

echo
echo "[7/7] Updating remote LXD/Incus Node Agents..."

"$PYTHON_BIN" - "$DB_PATH" <<'PY'
import sqlite3
import requests
import shlex
import time
import sys

db_path = sys.argv[1]

try:
    db = sqlite3.connect(db_path)
    db.row_factory = sqlite3.Row
    nodes = db.execute("""
        SELECT id, name, url, api_key, verify_ssl, is_local, node_type
        FROM nodes
    """).fetchall()
    db.close()
except Exception as exc:
    print(f"Could not read node database: {exc}")
    sys.exit(0)

source_url = (
    "https://raw.githubusercontent.com/"
    "Purplenodes007/HVM-V10-Ultra/main/node/node.py"
)

for node in nodes:
    name = node["name"] or f"Node {node['id']}"
    node_type = (node["node_type"] or "").lower()

    if node["is_local"] or node_type not in ("lxd", "incus"):
        print(f"[SKIP] {name}: local or non-LXD/Incus node")
        continue

    base_url = (node["url"] or "").rstrip("/")
    api_key = node["api_key"] or ""
    verify = bool(node["verify_ssl"])

    if not base_url or not api_key:
        print(f"[SKIP] {name}: missing URL or API key")
        continue

    headers = {"X-API-Key": api_key}

    # This bootstrap works with older agents that do not yet have /api/update.
    remote_command = r"""
set -e
cd /opt/hvm-node
TMP="$(mktemp --suffix=.py /tmp/hvm-node-update.XXXXXX)"
curl -fL --retry 3 \
  https://raw.githubusercontent.com/Purplenodes007/HVM-V10-Ultra/main/node/node.py \
  -o "$TMP"
/opt/hvm-node/venv/bin/python -m py_compile "$TMP"
mkdir -p /var/backups/hvm-node
cp -a node.py "/var/backups/hvm-node/node.py-$(date +%Y%m%d-%H%M%S).bak"
chmod --reference=node.py "$TMP"
mv "$TMP" node.py
nohup bash -c 'sleep 3; systemctl restart hvm-node' \
  >/dev/null 2>&1 </dev/null &
"""

    try:
        response = requests.post(
            base_url + "/api/execute",
            headers=headers,
            json={"command": remote_command, "timeout": 120},
            timeout=150,
            verify=verify
        )

        if response.status_code != 200:
            print(f"[FAILED] {name}: update command HTTP {response.status_code}")
            continue

        result = response.json()
        if not result.get("success"):
            print(f"[FAILED] {name}: remote command failed")
            continue

        # Wait for the Node service to restart, then verify its API.
        verified = False
        for _ in range(30):
            time.sleep(2)
            try:
                health = requests.get(
                    base_url + "/api/health",
                    timeout=5,
                    verify=verify
                )
                info = requests.get(
                    base_url + "/api/info",
                    headers=headers,
                    timeout=5,
                    verify=verify
                )
                if health.ok and info.ok and info.json().get("success"):
                    print(
                        f"[UPDATED] {name}: "
                        f"version {info.json().get('version', 'unknown')}"
                    )
                    verified = True
                    break
            except requests.RequestException:
                pass

        if not verified:
            print(f"[WARNING] {name}: restart/update was not verified")

    except requests.RequestException as exc:
        print(f"[FAILED] {name}: {exc}")

print("Remote Node update checks completed.")
PY

echo
echo "======================================"
echo " HVM PANEL UPDATE FINISHED"
echo "======================================"
echo "Panel service: $(systemctl is-active "$SERVICE")"
echo "Panel backup:  $BACKUP_FILE"
[[ ! -f "$DB_BACKUP" ]] || echo "Database backup: $DB_BACKUP"
echo "Requirements and environment were preserved."
echo "Check logs: journalctl -u $SERVICE -n 100"
