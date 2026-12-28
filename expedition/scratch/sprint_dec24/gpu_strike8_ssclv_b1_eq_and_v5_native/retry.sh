#!/bin/bash
set -eu
until python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --check --min-mem-gib 12 --require-gpu-idle >> guard.log 2>&1; do sleep 10; done
exec ./local.sh "$@"
