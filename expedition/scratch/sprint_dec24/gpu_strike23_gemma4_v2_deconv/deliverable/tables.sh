#!/bin/bash
set -euo pipefail
bash guard.sh sweep books
for family in LUT_per_proj LUT_global; do
    for penalty in 0.01 1.0; do
        bash guard.sh sweep "$family" "$penalty"
    done
done
bash guard.sh sweep LUT_fixed
for phase in tables select norm final; do
    bash guard.sh rank "$phase"
done
