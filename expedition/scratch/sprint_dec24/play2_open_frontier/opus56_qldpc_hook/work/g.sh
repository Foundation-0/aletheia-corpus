#!/bin/bash
exec python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --pool lean --wait-seconds 900 --timeout-seconds 600 -- "$@"
