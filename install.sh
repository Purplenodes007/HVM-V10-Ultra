#!/usr/bin/env bash
set -Eeuo pipefail

REPO_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

# If launched directly using curl, download the complete repository.
if [[ ! -f "$REPO_DIR/installer/install.sh" ]]; then
    command -v curl >/dev/null || { echo "curl is required"; exit 1; }
    command -v tar >/dev/null || { echo "tar is required"; exit 1; }

    TMP_DIR="$(mktemp -d)"
    echo "Downloading HVM V10 Ultra..."
    curl -fL \
      https://github.com/Purplenodes007/HVM-V10-Ultra/archive/refs/heads/main.tar.gz \
      | tar -xz -C "$TMP_DIR"

    REPO_DIR="$TMP_DIR/HVM-V10-Ultra-main"
fi

while true; do
    clear || true
    echo "╔══════════════════════════════════════╗"
    echo "║          HVM V10 ULTRA               ║"
    echo "║       VPS MANAGEMENT SYSTEM          ║"
    echo "╠══════════════════════════════════════╣"
    echo "║  1. Install HVM Panel                ║"
    echo "║  2. Install HVM Node                 ║"
    echo "║  3. Update HVM Panel                 ║"
    echo "║  4. Update HVM Node                  ║"
    echo "║  0. Exit                             ║"
    echo "╠══════════════════════════════════════╣"
    echo "║       Made By PurpleGamerz           ║"
    echo "╚══════════════════════════════════════╝"
    echo
    read -rp "Select an option: " choice

    case "$choice" in
        1) bash "$REPO_DIR/installer/install.sh" panel ;;
        2) bash "$REPO_DIR/installer/install.sh" node ;;
        3) bash "$REPO_DIR/installer/update-panel.sh" ;;
        4) bash "$REPO_DIR/installer/update-node.sh" ;;
        0) exit 0 ;;
        *) echo "Invalid option."; sleep 2 ;;
    esac

    echo
    read -rp "Press Enter to return to menu..." _
done
