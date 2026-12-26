#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
export TRITON_CACHE_DIR=/tmp/triton_dory_v2 TOKENIZERS_PARALLELISM=false
p="$HOME/.venvs/aletheia-gpu/bin/python3"
for mode in normal optimised warnings; do
    case $mode in
        normal) opts=(-I -B);;
        optimised) opts=(-I -O -B);;
        warnings) opts=(-I -B -W error);;
    esac
    echo "$mode"
    "$p" "${opts[@]}" build_and_ablate_dory_v2.py --cpu-selftest
    "$p" "${opts[@]}" test_runtime.py
    "$p" "${opts[@]}" check_loader.py
    "$p" "${opts[@]}" -c 'import runpy; runpy.run_path("verify_v2.py"); runpy.run_path("card.py")'
done
"$p" -I -B - <<'PY'
from pathlib import Path
import ast
for src in [*Path('.').glob('*.py'), *Path.home().glob('hf-releases/dory2-4b-crystalspec-v2/*.py')]:
    if any(isinstance(node,ast.Assert) for node in ast.walk(ast.parse(src.read_text()))):
        raise RuntimeError(src)
print("R4 CPU 3/3 PASS")
PY
