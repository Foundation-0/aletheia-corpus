#!/bin/bash
set -eu
r=$(find ~/.cache/uv/archive-v0 -name ruff -type f -executable -print -quit)
"$r" format --no-cache "$@"
