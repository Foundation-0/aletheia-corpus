#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
H="$HOME/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4"
find "$H" github_engine_pkg PR_BODY.md -type f -name '*.md' -print0 | sort -z | while IFS= read -r -d '' doc; do
    python3 -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict "$doc"
done
