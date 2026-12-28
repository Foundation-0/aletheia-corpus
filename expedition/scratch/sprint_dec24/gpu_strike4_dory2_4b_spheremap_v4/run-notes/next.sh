#!/bin/bash
set -euo pipefail
while [[ ! -f results/evaluate-bf16.mib ]]; do sleep 1; done
grep -q '"success": true' results/evaluate-bf16.nvml.json
export PREVIOUS="$HOME/hf-releases/dory-2.0-4b-spheremap-v3-lut4"
export STAGE="$HOME/hf-releases/dory-2.0-4b-spheremap-v4-lut4"
p="$HOME/.venvs/aletheia-gpu/bin/python3"
./stage.sh quantize pure_adaptive
./stage.sh quantize protected_6down
./stage.sh parity shapes
./stage.sh rank validation
./stage.sh quantize recurrent_protected
for arm in pure_adaptive protected_6down recurrent_protected; do
    ./stage.sh evaluate "$arm" 16384
done
./stage.sh evaluate v3 full
(cd results && "$p" -I -B ../src/select_candidate.py)
./stage.sh evaluate v4 full
./stage.sh clockgate split
./stage.sh decode interleaved
