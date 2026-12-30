#!/usr/bin/env bash
source "$(dirname "$0")/env.sh"
cp ../SharpEffectiveABCHall.lean .build/
cd .build
lean -j4 -DwarningAsError=true -o SharpEffectiveABCHall.olean SharpEffectiveABCHall.lean > core.log 2>&1 || { head -40 core.log; exit 1; }
echo 'Identical Init arithmetic source checked on Lean 4.36.0'
