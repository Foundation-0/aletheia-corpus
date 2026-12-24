#!/bin/bash
set -euo pipefail
sha256sum ../LPI328_MASTER_SYNTHESIS_ASTRA.md PROTOCOL.md inventory.py inventory.json gpu.py monitor.py run_schurdiff_s1.sh "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" > freeze.sha256
