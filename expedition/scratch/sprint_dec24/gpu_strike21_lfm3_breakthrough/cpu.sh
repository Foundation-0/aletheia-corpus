#!/bin/bash
set -eu
cd "$(dirname "$0")"
eval "$(grep '^export ' guard.sh)"
export CUDA_VISIBLE_DEVICES=""
exec "$PYTHON_BIN" -I -B "$@"
