#!/usr/bin/env bash
set -Eeuo pipefail

APP_DIR="/opt/hvm-node"
NODE_FILE="$APP_DIR/node.py"
ENV_FILE="/etc/hvm-node.env"
SERVICE="hvm-node"
PYTHON="$APP_DIR/venv/bin/python"
SOURCE_URL="https://raw.githubusercontent.com/Purplenodes007/HVM-V10-Ultra/main/node/node.py"

if [[ "$EUID" -ne 0 ]]; then
    echo "ERROR: Run as root."
    exit 1
fi

for file in "$NODE_FILE" "$ENV_FILE" "$PYTHON"; do
    [[ -e "$file" ]] || {
        echo "ERROR: Required Node installation file not found: $file"
        exit 1
    }
done

command -v curl >/dev/null || { echo "ERROR: curl is required."; exit 1; }
command -v systemctl >/dev/null || exit 1

if ! systemctl is-active --quiet "$SERVICE"; then
    echo "ERROR: $SERVICE is not running. Fix the service before updating."
    exit 1
fi

NODE_PORT="$(awk -F= '$1=="HVM_NODE_PORT" {gsub(/[[:space:]\r]/,"",$2); print $2; exit}' "$ENV_FILE")"
NODE_PORT="${NODE_PORT:-8081}"

if [[ ! "$NODE_PORT" =~ ^[0-9]+$ ]] || (( NODE_PORT < 1 || NODE_PORT > 65535 )); then
    echo "ERROR: Invalid Node port in $ENV_FILE"
    exit 1
fi

echo "Checking existing Node health before update..."
if ! curl -fsS --max-time 5 "http://127.0.0.1:${NODE_PORT}/api/health" >/dev/null; then
    echo "ERROR: Existing Node health check failed. Update cancelled."
    exit 1
fi

STAMP="$(date +%Y%m%d-%H%M%S)-$$"
BACKUP_DIR="/var/backups/hvm-node"
BACKUP_FILE="$BACKUP_DIR/node.py-$STAMP.bak"
TMP_FILE="$(mktemp --suffix=.py /tmp/hvm-node-update.XXXXXX)"
NEW_FILE="$APP_DIR/node.py.new.$$"

cleanup() {
    rm -f "$TMP_FILE" "$NEW_FILE"
}
trap cleanup EXIT

echo "Downloading latest HVM Node Agent..."
curl -fL --retry 3 --connect-timeout 15 "$SOURCE_URL" -o "$TMP_FILE"

echo "Validating Python source..."
"$PYTHON" -m py_compile "$TMP_FILE"

if ! grep -q 'APP_VERSION' "$TMP_FILE"; then
    echo "ERROR: Downloaded file does not look like an HVM Node Agent."
    exit 1
fi

install -d -m 700 "$BACKUP_DIR"
cp -a "$NODE_FILE" "$BACKUP_FILE"
echo "Backup created: $BACKUP_FILE"

cp -p "$TMP_FILE" "$NEW_FILE"
chmod --reference="$NODE_FILE" "$NEW_FILE"
chown --reference="$NODE_FILE" "$NEW_FILE"

echo "Installing updated Node Agent..."
mv -f "$NEW_FILE" "$NODE_FILE"

echo "Restarting $SERVICE..."
if ! systemctl restart "$SERVICE"; then
    echo "WARNING: Restart command failed. Restoring previous Node..."
    cp -a "$BACKUP_FILE" "$NODE_FILE"
    systemctl restart "$SERVICE" || true
    exit 1
fi

echo "Checking Node health..."
HEALTH_OK=0
for attempt in $(seq 1 30); do
    if curl -fsS --max-time 3 \
        "http://127.0.0.1:${NODE_PORT}/api/health" >/dev/null 2>&1; then
        HEALTH_OK=1
        break
    fi
    sleep 2
done

if [[ "$HEALTH_OK" -ne 1 ]]; then
    echo "ERROR: Updated Node failed health check."
    echo "Rolling back to previous node.py..."

    ROLLBACK_FILE="$APP_DIR/node.py.rollback.$$"
    cp -a "$BACKUP_FILE" "$ROLLBACK_FILE"
    mv -f "$ROLLBACK_FILE" "$NODE_FILE"

    systemctl restart "$SERVICE" || true

    for attempt in $(seq 1 30); do
        if curl -fsS --max-time 3 \
            "http://127.0.0.1:${NODE_PORT}/api/health" >/dev/null 2>&1; then
            echo "Rollback successful. Previous Node is healthy."
            exit 1
        fi
        sleep 2
    done

    echo "CRITICAL: Rollback completed but Node health check still fails."
    echo "Check logs: journalctl -u $SERVICE -n 100 --no-pager"
    exit 1
fi

echo
echo "=========================================="
echo "       HVM NODE UPDATE SUCCESSFUL"
echo "=========================================="
echo "Node service : $SERVICE"
echo "Node port    : $NODE_PORT"
echo "Backup       : $BACKUP_FILE"
echo "API key      : Preserved"
echo "Environment  : Preserved"
echo "=========================================="
if systemctl is-active --quiet "$SERVICE"; then
    echo "Service status: active"
else
    echo "WARNING: Service is not active."
    exit 1
fi
