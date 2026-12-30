#!/usr/bin/env bash
set -euo pipefail
source env.sh
mkdir -p results/r4
python3 -I -B - <<'PY' > R4.txt
from pathlib import Path
import ast,hashlib,sys
s=Path('verify_door57_qldpc_exact.py').read_bytes()
if any(isinstance(v,ast.Assert) for v in ast.walk(ast.parse(s))):raise SystemExit('bare assertion')
print('Independent verifier SHA256',hashlib.sha256(s).hexdigest())
print('AST verified zero assert statements. Python',sys.version.split()[0])
PY
run_verifier() {
  local mode=$1
  shift
  local out=results/r4/$mode.jsonl
  local rc=0
  python3 -I -B "$@" verify_door57_qldpc_exact.py --mutations >"$out" 2>"results/r4/$mode.stderr" || rc=$?
  echo "python3 -I -B $* verify_door57_qldpc_exact.py --mutations  rc=$rc" >> R4.txt
  sha256sum "$out" >> R4.txt
  if [ "$rc" -ne 0 ];then cat "results/r4/$mode.stderr";exit "$rc";fi
  cmp results/r4/isolated.jsonl "$out"
}
run_verifier isolated
run_verifier optimized -O
run_verifier warnings -W error
run_verifier optimized2 -OO
python3 -I -B - <<'PY' >>R4.txt
import json
from pathlib import Path
rows=[json.loads(x) for x in Path('results/r4/isolated.jsonl').read_text().splitlines()]
if not rows or len(rows)!=len(list(Path('candidates').glob('*/exact.json'))):raise SystemExit('missing code')
print('PASS. Isolated, optimized and warnings-as-errors stdout are byte-identical. Additional -OO stdout matches.')
print(len(rows),'codes,',2*len(rows),'exhaustive side bounds,',sum(len(r['rejected'])for r in rows),'mutants rejected.')
print(*rows[0]['rejected'])
PY
cat R4.txt
