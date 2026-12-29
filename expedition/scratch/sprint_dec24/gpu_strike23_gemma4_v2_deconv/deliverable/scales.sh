#!/bin/bash
set -euo pipefail
for s in J_local J_dc GS_local_100 GS_local_90 GS_local_80; do
    bash guard.sh sweep "$s"
done
bash guard.sh rank scales
