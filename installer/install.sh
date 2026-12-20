#!/usr/bin/env bash
set -Eeuo pipefail

MODE="${1:-}"
REPO_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"

if [[ "$EUID" -ne 0 ]]; then
    echo "Please run this installer as root."
    exit 1
fi

if [[ "$MODE" != "panel" && "$MODE" != "node" ]]; then
    echo "Usage: bash installer/install.sh panel|node"
    exit 1
fi

if [[ ! -f /etc/os-release ]]; then
    echo "Cannot identify operating system."
    exit 1
fi

. /etc/os-release

if [[ "$ID" != "ubuntu" ]]; then
    echo "ERROR: Only Ubuntu is supported."
    exit 1
fi

case "$VERSION_ID" in
    22.04|24.04|26.04)
        echo "Supported Ubuntu version detected: Ubuntu $VERSION_ID"
        ;;
    *)
        echo "ERROR: Unsupported Ubuntu version: $VERSION_ID"
        echo "Supported versions: 22.04 LTS, 24.04 LTS, 26.04 LTS"
        exit 1
        ;;
esac

export DEBIAN_FRONTEND=noninteractive

echo "Updating package lists..."
apt-get update
apt-get install -y python3 python3-venv python3-pip curl ca-certificates

if [[ "$MODE" == "panel" ]]; then
    APP_DIR="/opt/hvm-panel"
    ENV_FILE="/etc/hvm-panel.env"

    if [[ -e "$APP_DIR" ]]; then
        echo "Installation directory already exists: $APP_DIR"
        echo "Nothing was overwritten. Back up or manually review it first."
        exit 1
    fi

    if [[ ! -f "$REPO_DIR/panel/hvm.py" || ! -f "$REPO_DIR/panel/requirements.txt" ]]; then
        echo "Panel source files are missing from the repository."
        exit 1
    fi

    echo "Installing HVM Panel..."
    install -d -m 755 "$APP_DIR"
    cp -a "$REPO_DIR/panel/." "$APP_DIR/"

    python3 -m venv "$APP_DIR/venv"
    "$APP_DIR/venv/bin/pip" install --upgrade pip
    "$APP_DIR/venv/bin/pip" install -r "$APP_DIR/requirements.txt"

    if [[ ! -e "$ENV_FILE" ]]; then
        PANEL_SECRET="$(python3 -c 'import secrets; print(secrets.token_urlsafe(48))')"
        cat > "$ENV_FILE" <<ENV
MAIN_ADMIN_USERNAME=admin
MAIN_ADMIN_PASSWORD=admin123
MAIN_ADMIN_EMAIL=admin@localhost
SECRET_KEY=$PANEL_SECRET
DATABASE_PATH=/opt/hvm-panel/hvm.db
HOST=0.0.0.0
PORT=5000
DEBUG_MODE=False
ENV
        chmod 600 "$ENV_FILE"
    else
        echo "Existing environment file preserved: $ENV_FILE"
    fi

    # Add missing defaults without replacing existing settings.
    grep -q '^MAIN_ADMIN_USERNAME=' "$ENV_FILE" || echo 'MAIN_ADMIN_USERNAME=admin' >> "$ENV_FILE"
    grep -q '^MAIN_ADMIN_PASSWORD=' "$ENV_FILE" || echo 'MAIN_ADMIN_PASSWORD=admin123' >> "$ENV_FILE"
    grep -q '^MAIN_ADMIN_EMAIL=' "$ENV_FILE" || echo 'MAIN_ADMIN_EMAIL=admin@localhost' >> "$ENV_FILE"
    grep -q '^SECRET_KEY=' "$ENV_FILE" || echo "SECRET_KEY=$(python3 -c 'import secrets; print(secrets.token_urlsafe(48))')" >> "$ENV_FILE"
    grep -q '^DATABASE_PATH=' "$ENV_FILE" || echo 'DATABASE_PATH=/opt/hvm-panel/hvm.db' >> "$ENV_FILE"
    chmod 600 "$ENV_FILE"

    # Ensure required panel environment settings exist.
    grep -q '^MAIN_ADMIN_USERNAME=' "$ENV_FILE" || echo 'MAIN_ADMIN_USERNAME=admin' >> "$ENV_FILE"
    grep -q '^MAIN_ADMIN_PASSWORD=' "$ENV_FILE" || echo 'MAIN_ADMIN_PASSWORD=admin123' >> "$ENV_FILE"
    grep -q '^MAIN_ADMIN_EMAIL=' "$ENV_FILE" || echo 'MAIN_ADMIN_EMAIL=admin@localhost' >> "$ENV_FILE"
    grep -q '^SECRET_KEY=' "$ENV_FILE" || echo "SECRET_KEY=$(python3 -c 'import secrets; print(secrets.token_urlsafe(48))')" >> "$ENV_FILE"
    grep -q '^DATABASE_PATH=' "$ENV_FILE" || echo 'DATABASE_PATH=/opt/hvm-panel/hvm.db' >> "$ENV_FILE"
    chmod 600 "$ENV_FILE"

    cat > /etc/systemd/system/hvm-panel.service <<SERVICE
[Unit]
Description=HVM V10 Ultra Panel
After=network.target

[Service]
Type=simple
WorkingDirectory=$APP_DIR
EnvironmentFile=-$ENV_FILE
ExecStart=$APP_DIR/venv/bin/python $APP_DIR/hvm.py
Restart=on-failure
RestartSec=5
User=root

[Install]
WantedBy=multi-user.target
SERVICE

    systemctl daemon-reload
    systemctl enable --now hvm-panel

    echo
    echo "HVM Panel installation completed."
    echo "Service: hvm-panel"
    echo "Directory: $APP_DIR"
    echo "Environment: $ENV_FILE"
    echo
    echo "Check status: systemctl status hvm-panel"
    echo "View logs: journalctl -u hvm-panel -f"
    echo "Fresh-install default login: admin / admin123"
    echo "Change the default password after your first login."

elif [[ "$MODE" == "node" ]]; then
    APP_DIR="/opt/hvm-node"
    ENV_FILE="/etc/hvm-node.env"

    if [[ -e "$APP_DIR" ]]; then
        echo "Installation directory already exists: $APP_DIR"
        echo "Nothing was overwritten."
        exit 1
    fi

    if [[ ! -f "$REPO_DIR/node/node.py" || ! -f "$REPO_DIR/node/requirements.txt" ]]; then
        echo "Node source files are missing from the repository."
        exit 1
    fi

    # Detect an existing Incus installation first.
    if command -v incus >/dev/null 2>&1; then
        RUNTIME="Incus"
    elif command -v snap >/dev/null 2>&1 && snap list lxd >/dev/null 2>&1; then
        RUNTIME="LXD"
    else
        echo "LXD is not installed. Installing LXD automatically..."

        # Do not overwrite or conflict with classic Linux LXC.
        if command -v lxc >/dev/null 2>&1; then
            echo "ERROR: An existing non-Snap LXC command was detected."
            echo "Please review it before installing LXD to avoid conflicts."
            exit 1
        fi

        apt-get install -y snapd
        systemctl enable --now snapd.socket
        snap install lxd

        LXD_BIN="$(command -v lxd || true)"
        if [[ -z "$LXD_BIN" && -x /snap/bin/lxd ]]; then
            LXD_BIN="/snap/bin/lxd"
        fi

        if [[ -z "$LXD_BIN" ]]; then
            echo "ERROR: LXD command was not found after installation."
            exit 1
        fi

        echo "Initializing new LXD installation..."
        "$LXD_BIN" init --auto

        RUNTIME="LXD"
    fi

    echo "Detected runtime: $RUNTIME"
    echo "Installing HVM Node..."

    install -d -m 755 "$APP_DIR"
    cp -a "$REPO_DIR/node/." "$APP_DIR/"

    python3 -m venv "$APP_DIR/venv"
    "$APP_DIR/venv/bin/pip" install --upgrade pip
    "$APP_DIR/venv/bin/pip" install -r "$APP_DIR/requirements.txt"

    if [[ ! -e "$ENV_FILE" ]]; then
        NODE_KEY="$("$APP_DIR/venv/bin/python" -c 'import secrets; print(secrets.token_urlsafe(48))')"
        cat > "$ENV_FILE" <<ENV
HVM_NODE_API_KEY=$NODE_KEY
HVM_NODE_PORT=8081
ENV
        chmod 600 "$ENV_FILE"
    else
        echo "Existing node environment file preserved."
    fi

    if ! grep -q '^HVM_NODE_API_KEY=.' "$ENV_FILE"; then
        echo "ERROR: Node API key is missing from $ENV_FILE"
        echo "No service was installed. Configure the key first."
        exit 1
    fi
    grep -q '^HVM_NODE_PORT=' "$ENV_FILE" || echo 'HVM_NODE_PORT=8081' >> "$ENV_FILE"
    chmod 600 "$ENV_FILE"

    # Ensure the node API key exists before creating its service.
    if ! grep -q '^HVM_NODE_API_KEY=.' "$ENV_FILE"; then
        echo "ERROR: Node API key is missing from $ENV_FILE"
        exit 1
    fi
    grep -q '^HVM_NODE_PORT=' "$ENV_FILE" || echo 'HVM_NODE_PORT=8081' >> "$ENV_FILE"
    chmod 600 "$ENV_FILE"

    cat > /etc/systemd/system/hvm-node.service <<SERVICE
[Unit]
Description=HVM V10 Ultra Node Agent
After=network.target

[Service]
Type=simple
WorkingDirectory=$APP_DIR
EnvironmentFile=$ENV_FILE
ExecStart=$APP_DIR/venv/bin/gunicorn --workers 1 --threads 8 --bind 0.0.0.0:8081 --timeout 0 node:app
Restart=on-failure
RestartSec=5
User=root

[Install]
WantedBy=multi-user.target
SERVICE

    systemctl daemon-reload
    systemctl enable --now hvm-node

    echo
    echo "HVM Node installation completed."
    echo "Runtime: $RUNTIME"
    echo "Port: 8081"
    echo "Service: hvm-node"
    echo "API key file: $ENV_FILE"
    echo
    echo "Health check:"
    curl -fsS http://127.0.0.1:8081/api/health || true
    echo
    echo "Check status: systemctl status hvm-node"
    echo "View logs: journalctl -u hvm-node -f"
    echo
    echo "IMPORTANT: Restrict port 8081 to trusted panel IPs/private network."
fi
