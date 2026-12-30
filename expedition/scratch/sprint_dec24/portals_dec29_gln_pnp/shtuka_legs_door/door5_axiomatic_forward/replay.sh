#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
mkdir -p evidence
tmp=$(mktemp -d ./.parity.XXXXXXXX)
trap 'rm -rf -- "$tmp"' EXIT
files=(exact.py verify_shtukacondition_moduli.py verify_axiomatic_shtuka_algo.py verify_shtuka_rollout.py)
{
  python3 --version
  python3 -I -B -W error - "${files[@]}" <<'PY'
import ast
from pathlib import Path
import sys
for path in sys.argv[1:]:
    for n in ast.walk(ast.parse(Path(path).read_bytes(), path)):
        if (isinstance(n, ast.Assert)
            or isinstance(n, ast.Constant) and isinstance(n.value, (float,complex))
            or isinstance(n, ast.Name) and n.id in ("float","complex")):
            raise SystemExit(f"invalid expression in {path} at line {n.lineno}")
print("AST PASS, no bare assertions or inexact literals/types")
PY
  sha256sum "${files[@]}" replay.sh check_lean.sh AxiomaticShtukaCore.lean
} | tee "$tmp/inputs.txt"

run_mode() {
  local mode=$1
  shift
  echo "Running $mode python3 $*"
  python3 "$@" "${files[1]}" --catalog "$tmp/$mode.jsonl" > "$tmp/5A.$mode.txt"
  python3 "$@" "${files[2]}" > "$tmp/5B.$mode.txt"
  python3 "$@" "${files[3]}" > "$tmp/5C.$mode.txt"
}
run_mode plain -I -B
run_mode optimized -I -O -B
run_mode strict -I -B -W error
for mode in optimized strict; do
  for engine in 5A 5B 5C; do
    cmp "$tmp/$engine.plain.txt" "$tmp/$engine.$mode.txt"
  done
  cmp "$tmp/plain.jsonl" "$tmp/$mode.jsonl"
done
mv "$tmp/plain.jsonl" evidence/leg_catalog.jsonl
mv "$tmp"/*.txt evidence/
(cd evidence && sha256sum inputs.txt 5{A,B,C}.{plain,optimized,strict}.txt leg_catalog.jsonl > R4.sha256 && sha256sum -c R4.sha256)
echo "R4 3/3 all exit 0. Equal stdout for each engine and byte-identical catalogues."
