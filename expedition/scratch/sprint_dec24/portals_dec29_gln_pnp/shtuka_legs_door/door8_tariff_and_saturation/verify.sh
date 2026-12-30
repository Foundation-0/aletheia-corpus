#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
export LC_ALL=C
lean="$HOME/.elan/toolchains/leanprover--lean4---v4.33.1/bin/lean"
proof=SharpTariffAndSaturation.lean
oracle=verify_tariff_and_saturation.py
{
  echo "Door 8A standalone verification"
  date -u '+%Y-%m-%d %H:%M:%S UTC'
  echo 'CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1'
  python3 --version
  "$lean" --version
  echo "$lean -j4 -DwarningAsError=true $proof"
  start=$(date +%s%N)
  "$lean" -j4 -DwarningAsError=true "$proof" > axioms.txt
  echo "Lean exit 0; wall milliseconds $(( ($(date +%s%N)-start)/1000000 ))"
  cat axioms.txt
  python3 -I -B -W error - "$proof" "$oracle" <<'PY'
import ast
import re
import sys
from pathlib import Path

source = Path(sys.argv[1]).read_text()
if re.findall(r'^import .*', source, re.M) != ['import Init'] or 'set_option autoImplicit false' not in source:
    raise ValueError('Lean header')
if re.search(r'\b(sorry|sorryAx|admit|axiom|unsafe|native_decide|opaque|extern|implemented_by|run_cmd)\b', source):
    raise ValueError('unexpected Lean token')
names = []
scope = []
for line in source.splitlines():
    if line.startswith('namespace '):
        scope.append(line.split()[1])
    if line.startswith('end ') and scope.pop() != line.split()[1]:
        raise ValueError('scope')
    if line.startswith('theorem '):
        names.append('.'.join(scope+[line.split()[1]]))
if not names or names != re.findall(r'^#print axioms (.+)$', source, re.M):
    raise ValueError('missing axiom request')
receipt = Path('axioms.txt').read_text().splitlines()
if len(names) != len(receipt):
    raise ValueError('diagnostics')
for name, text in zip(names, receipt, strict=True):
    m = re.fullmatch(r"'(.+)' depends on axioms: \[(.*)\]", text)
    if not m or name != m[1] or set(m[2].split(', ')) - {'propext','Quot.sound','Classical.choice'}:
        raise ValueError(text)
print(len(names), 'theorems checked; all axiom lists recorded; standard axioms only')
tree = ast.parse(Path(sys.argv[2]).read_text())
for node in ast.walk(tree):
    if (isinstance(node, ast.Assert) or
        isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)) or
        isinstance(node, ast.Name) and node.id in {'float', 'complex'}):
        raise ValueError(node.lineno)
print('Python AST: no bare assertions, floating or complex literals or constructors')
PY
  for mode in default optimized warnings; do
    case $mode in
      default) flags=(-I -B) ;;
      optimized) flags=(-I -O -B) ;;
      warnings) flags=(-I -B -W error) ;;
    esac
    echo "python3 ${flags[*]} $oracle > r4-$mode.txt"
    python3 "${flags[@]}" "$oracle" > "r4-$mode.txt"
    tail -1 "r4-$mode.txt"
    echo 'exit 0'
  done
  cmp r4-default.txt r4-optimized.txt
  cmp r4-default.txt r4-warnings.txt
  wc -c r4-*.txt
  sha256sum "$proof" "$oracle" verify.sh axioms.txt r4-*.txt
  echo "PASS R4 3/3, byte-identical"
} | tee VERIFICATION.txt
