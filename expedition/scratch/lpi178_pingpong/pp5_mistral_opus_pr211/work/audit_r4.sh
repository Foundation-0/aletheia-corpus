#!/usr/bin/env bash
# 3-mode R4 parity + AST audit (0 float literals/calls, 0 bare assert) for Round 2 scripts.
set -euo pipefail
cd "$(dirname "$0")"
for f in trackA_compact_pell_cert.py trackB_gibbs_barrier.py trackC_witness_check.py; do
  python3 -I -B - "$f" <<'PY'
import ast, sys
src = open(sys.argv[1]).read()
t = ast.parse(src)
fl = sum(1 for n in ast.walk(t) if isinstance(n, ast.Constant) and isinstance(n.value, float))
fc = sum(1 for n in ast.walk(t) if isinstance(n, ast.Call) and getattr(n.func, "id", "") == "float")
fm = sum(1 for n in ast.walk(t) if isinstance(n, ast.Attribute) and isinstance(n.value, ast.Name) and n.value.id == "math")
asr = sum(1 for n in ast.walk(t) if isinstance(n, ast.Assert))
print(f"{sys.argv[1]}: float_literals={fl} float_calls={fc} math_refs={fm} bare_asserts={asr}")
sys.exit(1 if fl + fc + fm + asr else 0)
PY
  h1=$(python3 -I -B "$f" | sha256sum | cut -c1-16)
  h2=$(python3 -I -O -B "$f" | sha256sum | cut -c1-16)
  h3=$(python3 -I -B -W error "$f" | sha256sum | cut -c1-16)
  if [ "$h1" = "$h2" ] && [ "$h2" = "$h3" ]; then echo "  R4 parity OK $h1"; else echo "  R4 MISMATCH $h1 $h2 $h3"; exit 1; fi
done
