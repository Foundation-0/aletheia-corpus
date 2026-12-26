#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
PY="$HOME/.venvs/aletheia-gpu/bin/python3"

if [ ! -f manifest_c.json ]; then
    "$PY" -I -B build_manifest_c.py
fi

for mode in A B C; do
    case "$mode" in
        A) args=(-I -B) ;;
        B) args=(-I -O -B) ;;
        C) args=(-I -B -W error) ;;
    esac
    "$PY" "${args[@]}" verify_hermitian_weft_cpu_prep.py > "r4_${mode}.out" 2> "r4_${mode}.err"
    test ! -s "r4_${mode}.err"
    cmp r4_A.out "r4_${mode}.out"
done

"$PY" -I -B - <<'PY'
import ast, pathlib
for name in ("build_manifest_c.py", "hermitian_weft_model.py", "verify_hermitian_weft_cpu_prep.py"):
    tree = ast.parse(pathlib.Path(name).read_bytes())
    n_assert = sum(isinstance(n, ast.Assert) for n in ast.walk(tree))
    print(f"AST {name}: Assert={n_assert}")
    if n_assert:
        raise SystemExit(1)
PY

cat r4_A.out
sha256sum r4_A.out r4_B.out r4_C.out manifest_c.json build_manifest_c.py hermitian_weft_model.py verify_hermitian_weft_cpu_prep.py
