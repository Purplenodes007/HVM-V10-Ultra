#!/usr/bin/env bash
set -Eeuo pipefail

APP_DIR="/opt/hvm-panel"
ENV_FILE="/etc/hvm-panel.env"
SERVICE="hvm-panel"
REPO_URL="https://github.com/Purplenodes007/HVM-V10-Ultra/archive/refs/heads/main.tar.gz"

if [[ "$EUID" -ne 0 ]]; then
    echo "Please run as root."
    exit 1
fi

if [[ ! -d "$APP_DIR" || ! -f "$APP_DIR/hvm.py" ]]; then
    echo "ERROR: HVM Panel installation not found at $APP_DIR"
    exit 1
fi

if [[ ! -f "$APP_DIR/requirements.txt" || ! -x "$APP_DIR/venv/bin/python" ]]; then
    echo "ERROR: Existing Panel installation is incomplete."
    exit 1
fi

if [[ ! -f "$ENV_FILE" ]]; then
    echo "ERROR: Panel environment file is missing: $ENV_FILE"
    exit 1
fi

if ! systemctl cat "$SERVICE" >/dev/null 2>&1; then
    echo "ERROR: hvm-panel systemd service not found."
    exit 1
fi

command -v curl >/dev/null
command -v tar >/dev/null

STAMP="$(date +%Y%m%d-%H%M%S)"
BACKUP_DIR="/var/backups/hvm-panel"
BACKUP_FILE="$BACKUP_DIR/panel-$STAMP.tar.gz"
TMP_DIR="$(mktemp -d)"

cleanup() {
    rm -rf "$TMP_DIR"
}
trap cleanup EXIT

mkdir -p "$BACKUP_DIR"
chmod 700 "$BACKUP_DIR"

echo "Downloading latest HVM Panel from GitHub..."
curl -fL --retry 3 "$REPO_URL" -o "$TMP_DIR/repository.tar.gz"

mkdir "$TMP_DIR/source"
tar -xzf "$TMP_DIR/repository.tar.gz" -C "$TMP_DIR/source"

SOURCE_DIR="$TMP_DIR/source/HVM-V10-Ultra-main/panel"

if [[ ! -f "$SOURCE_DIR/hvm.py" || ! -f "$SOURCE_DIR/requirements.txt" ]]; then
    echo "ERROR: Downloaded Panel source is invalid."
    exit 1
fi

echo "Creating complete Panel and configuration backup..."
tar -czf "$BACKUP_FILE" -C / opt/hvm-panel etc/hvm-panel.env
chmod 600 "$BACKUP_FILE"

echo "Backup created: $BACKUP_FILE"

echo "Stopping HVM Panel before updating..."
systemctl stop "$SERVICE"

echo "Updating Panel source files..."
if ! cp -a "$SOURCE_DIR/." "$APP_DIR/"; then
    echo "ERROR: Source update failed. Restoring backup..."
    rm -rf "$APP_DIR"
    tar -xzf "$BACKUP_FILE" -C /
    systemctl daemon-reload
    systemctl restart "$SERVICE" || true
    exit 1
fi

echo "Updating Python dependencies..."
if ! "$APP_DIR/venv/bin/python" -m pip install --upgrade pip ||
   ! "$APP_DIR/venv/bin/python" -m pip install -r "$APP_DIR/requirements.txt"; then
    echo "ERROR: Dependency update failed. Restoring backup..."
    rm -rf "$APP_DIR"
    tar -xzf "$BACKUP_FILE" -C /
    systemctl daemon-reload
    systemctl restart "$SERVICE" || true
    exit 1
fi

echo "Checking Python syntax..."
if ! "$APP_DIR/venv/bin/python" -m py_compile \
    "$APP_DIR/hvm.py" "$APP_DIR/api.py" "$APP_DIR/license_manager.py"; then
    echo "ERROR: Python validation failed. Restoring backup..."
    rm -rf "$APP_DIR"
    tar -xzf "$BACKUP_FILE" -C /
    systemctl daemon-reload
    systemctl restart "$SERVICE" || true
    exit 1
fi

echo "Restarting HVM Panel..."
if ! systemctl restart "$SERVICE" ||
   ! systemctl is-active --quiet "$SERVICE"; then
    echo "ERROR: Updated Panel failed to start. Restoring backup..."
    rm -rf "$APP_DIR"
    tar -xzf "$BACKUP_FILE" -C /
    systemctl daemon-reload
    systemctl restart "$SERVICE" || true
    echo "Rollback attempted. Check: journalctl -u $SERVICE -n 100"
    exit 1
fi

echo
echo "======================================"
echo " HVM PANEL UPDATE SUCCESSFUL"
echo "======================================"
echo "Backup: $BACKUP_FILE"
echo "Service: $(systemctl is-active "$SERVICE")"
echo "Database and environment configuration preserved."
echo
echo "Check logs: journalctl -u hvm-panel -f"
