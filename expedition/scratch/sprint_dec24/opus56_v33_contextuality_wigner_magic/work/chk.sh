#!/bin/bash
# parallel compile of modules, 55s cap each
cd "$(dirname "$0")/../deliverable"
for m in "$@"; do ( S=$SECONDS; timeout 55 lake env lean -o .lake/build/lib/lean/ContextualityWignerMagic/$m.olean ContextualityWignerMagic/$m.lean > ../work/$m.out 2>&1; echo "$m rc=$? $((SECONDS-S))s"; grep -A${L:-14} -E "error|warning" ../work/$m.out | head -${N:-40} ) & done; wait
