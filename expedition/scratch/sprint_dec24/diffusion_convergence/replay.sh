#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
python="$HOME/.venvs/aletheia-gpu/bin/python3"
probe=verify_diffusion_convergence_lpi327.py
for mode in A B C D; do
    case $mode in
        A) args=(-I -B) ;;
        B) args=(-I -O -B) ;;
        C) args=(-I -B -W error) ;;
        D) args=(-I -O -B -W error) ;;
    esac
    "$python" "${args[@]}" "$probe" > "evidence/$mode.out" 2>"evidence/$mode.err"
    test ! -s "evidence/$mode.err"
    cmp evidence/A.out "evidence/$mode.out"
done
"$python" -I -B - "$probe" <<'PY'
import ast,sys,pathlib
nodes = list(ast.walk(ast.parse(pathlib.Path(sys.argv[1]).read_bytes())))
for kind in (ast.Assert,ast.BoolOp):
    print(kind.__name__,sum(isinstance(n,kind) for n in nodes))
if any(isinstance(n,ast.Assert) for n in nodes):
    raise SystemExit(1)
PY
cat evidence/A.out
sha256sum evidence/{A,B,C,D}.out "$probe" evidence/schedules.jsonl
