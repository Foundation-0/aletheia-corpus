#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
mkdir -p receipts
export CUDA_VISIBLE_DEVICES=""
file=verify_pr102_wave7_theorems10_11.py
python3 -I -B - "$file" <<'PY'
import sys,ast,pathlib
src = pathlib.Path(sys.argv[1]).read_text()
tree = ast.parse(src)
n = sum(isinstance(a,ast.Assert) for a in ast.walk(tree))
print(sys.version, 'bare asserts:',n)
if n: raise SystemExit(1)
PY
run_mode() {
    local name="$1"
    shift
    python3 "$@" "$file" > "receipts/$name.stdout" 2> "receipts/$name.stderr"
    test ! -s "receipts/$name.stderr"
    grep -q '^PASS: independent analytic controls' "receipts/$name.stdout"
    printf '%s  %s  exit 0, stderr empty\n' "$name" "$*"
}
run_mode normal -I -B &
p1=$!
run_mode optimized -I -O -B &
p2=$!
run_mode warnings -I -B -W error &
p3=$!
wait "$p1"
wait "$p2"
wait "$p3"
cmp receipts/normal.stdout receipts/optimized.stdout
cmp receipts/normal.stdout receipts/warnings.stdout
sha256sum "$file" receipts/{normal,optimized,warnings}.stdout | tee receipts/r4.sha256
wc -c receipts/*.stdout
echo 'R4 PASS 3/3, byte-identical'
