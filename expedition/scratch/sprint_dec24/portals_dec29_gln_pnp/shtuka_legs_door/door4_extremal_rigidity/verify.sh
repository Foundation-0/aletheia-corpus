#!/usr/bin/env bash
# Run from anywhere. Plain Lean only, with no project imports or Lake state.
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
cd -- "$(dirname -- "$0")"
scratch=$(mktemp -d ./.door4-check.XXXXXXXX)
trap 'rm -rf -- "$scratch"' EXIT
oracle=verify_extremal_rigidity_engine.py
formal=ExtremalRigidityShtuka.lean
sha256sum "$oracle" "$formal"
python3 --version
python3 -I -B - "$oracle" <<'PY'
import ast
from pathlib import Path
import sys
tree = ast.parse(Path(sys.argv[1]).read_text())
for node in ast.walk(tree):
    if isinstance(node, ast.Assert):
        raise SystemExit("bare assertion")
    if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
        raise SystemExit("inexact numeric literal")
print("AST check passed, zero bare assertions or floating-point literals")
PY
python3 -I -B "$oracle" > "$scratch/plain"
python3 -I -O -B "$oracle" > "$scratch/optimized"
python3 -I -B -W error "$oracle" > "$scratch/strict"
cmp "$scratch/plain" "$scratch/optimized"
cmp "$scratch/plain" "$scratch/strict"
cat "$scratch/plain"
printf 'R4 3/3 byte-identical stdout, SHA-256 '
sha256sum < "$scratch/plain" | cut -d' ' -f1
if grep -nE '(^|[^[:alnum:]_])(axiom|sorry|admit|native_decide|unsafe|extern|opaque|implemented_by)([^[:alnum:]_]|$)' "$formal"; then
    echo "unexpected declaration or placeholder"
    exit 1
fi
mem=$(awk '/^MemAvailable:/ {print $2}' /proc/meminfo)
gpu=$(nvidia-smi --query-gpu=utilization.gpu --format=csv,noheader,nounits || echo unknown)
pids=$(nvidia-smi --query-compute-apps=pid --format=csv,noheader || echo unknown)
echo "MemAvailable ${mem} KiB, GPU ${gpu}%, compute PID [${pids}]"
if (( mem < 12582912 )) || [[ "$gpu" != 0 || -n "$pids" ]]; then
    echo 'Lean uncompiled_source on this run (resource guard)'
    exit 3
fi
cp "$formal" "$scratch/"
(
    cd "$scratch"
    toolchain=+leanprover/lean4:v4.33.1
    lean "$toolchain" --version
    lean "$toolchain" -DwarningAsError=true "$formal"
    echo "Standalone Lean PASS"
    cp "$formal" Audit.lean
    cat >> Audit.lean <<'EOF'
#print axioms Door4.fixed_of_unique
#print axioms Door4.fixed_iff_feasible
#print axioms Door4.Family.rigidity
#print axioms Door4.Matrix2.short_of_generators
#print axioms Door4.Matrix2.flip_inner
#print axioms Door4.Matrix2.cyclic
#print axioms Door4.Matrix2.unique
#print axioms Door4.Matrix2.move_preserves
#print axioms Door4.Matrix2.all_minimizers
#print axioms Door4.Matrix2.distinct_scales
#print axioms Door4.Jets.Table.m_nonneg
#print axioms Door4.Jets.Table.mass
#print axioms Door4.Jets.Table.size
#print axioms Door4.Jets.Table.antisymmetry
#print axioms Door4.Jets.Table.count_rev
#print axioms Door4.Jets.Table.weight
#print axioms Door4.Jets.compact_support
#print axioms Door4.Jets.Orbit.dilation_conservation
#print axioms Door4.Jets.two_legs
#print axioms Door4.Jets.lineOrbit_checked
EOF
    lean "$toolchain" -DwarningAsError=true Audit.lean
)
