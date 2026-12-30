#!/usr/bin/env bash
set -eu
cd "$(dirname "$0")"
source env.sh
base=$PWD
mkdir -p scratch/off
export LEAN_PATH="$base/scratch/off:$LEAN_PATH"
lean -j1 -o scratch/off/Standalone.olean Standalone.lean > evidence/standalone-prep.log 2>&1
cd evidence/src
for src in AbcConjecture/Foundations/Statement/AbcConjecture AbcConjecture/NumberFields/{Foundations/Statement,Statement/Explicit} AbelianVarieties/IsogenyEstimate/Statement ZilberPink/{Siegel,Shimura,ModularCurves,Modular,Tori,UniversalFamily,EllipticPowers,ShimuraEffective}/Statement ZilberPink/AbelianType/Statements/ZilberPink; do
  mkdir -p "$base/scratch/off/$(dirname "$src")"
  echo "$src"
  lean -j2 -o "$base/scratch/off/$src.olean" "$src.lean"
done
cd "$base"
lean -j2 OffList.lean

