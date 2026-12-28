#!/bin/bash
set -eu
export RUFF_CACHE_DIR="$PWD/temporary/ruff"
ruff=$(echo ~/.cache/uv/archive-v0/doIx*/ruff-*/scripts/ruff)
"$ruff" check --select F401,F841 --fix deliverable/src
"$ruff" format deliverable/src
