#!/usr/bin/env bash
# Serves the panel on this computer only. It prints the address and does not open a browser. Ctrl-C stops it.
set -euo pipefail
cd "$(dirname "$(readlink -f "$0")")/app"
echo "Panel ready at http://127.0.0.1:8765  (Ctrl-C to stop)"
exec python3 -m http.server 8765 --bind 127.0.0.1
