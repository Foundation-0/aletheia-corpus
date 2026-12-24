#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES="" HIP_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1 MKL_NUM_THREADS=1 TMPDIR="$PWD"
python3 -I -B -W error - <<'PY'
import ast
from pathlib import Path
for name in ("probe.py", "cache_check.py"):
    tree = ast.parse(Path(name).read_text())
    if any(isinstance(node, ast.Assert) for node in ast.walk(tree)):
        raise RuntimeError("bare assertion in " + name)
print("AST check passed")
PY
for script in probe cache_check; do
    python3 -I -B "$script.py" > "$script.normal.log"
    python3 -I -O -B "$script.py" > "$script.optimized.log"
    python3 -I -B -W error "$script.py" > "$script.strict.log"
    cmp "$script.normal.log" "$script.optimized.log"
    cmp "$script.normal.log" "$script.strict.log"
    printf '%s parity passed\n' "$script"
done
sha256sum verify.sh probe.py cache_check.py {probe,cache_check}.{normal,optimized,strict}.log > SHA256SUMS
sha256sum -c SHA256SUMS
