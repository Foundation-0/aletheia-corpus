#!/bin/bash
cd "$(dirname "$0")/.."; work/g.sh work/chk.sh Base.Sums Base.Group Base.Tanner Base.Holonomy,Base.Local IntSum,Base.TwoBlock,Schedule Pauli,Base.FirstRound,Base.Depth,Subgroup Balance,Circuit,Base.Twin LiftedProduct Hook,Base.TwinCover,Averaging TwinChar,Bicycle Collision,TwinHook Tradeoff "$@" > work/chk.out 2>&1; echo "exit $?" >> work/chk.out
