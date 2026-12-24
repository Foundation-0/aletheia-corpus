#!/bin/bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES="" TMPDIR="$PWD"
ulimit -v 1048576
sha256sum -c host_sensor_trace.sha256 sparse_trace.sha256
python3 -I -B - <<'PY'
import ast
from pathlib import Path
for path in Path('.').glob("*.py"):
    if any(isinstance(node,ast.Assert) for node in ast.walk(ast.parse(path.read_bytes()))):
        raise ValueError(str(path)+" has a bare assert")
PY
for script in sensor_woodbury_mcp sparse_check; do
    file=replay.json
    if [[ "$script" == sparse_check ]]; then file=sparse_replay.json; fi
    python3 -I -B "$script.py" > "$file"
    python3 -I -O -B "$script.py" | cmp "$file" -
    python3 -I -B -W error "$script.py" | cmp "$file" -
    printf '%s passed all three modes\n' "$script"
    sha256sum "$file"
done
