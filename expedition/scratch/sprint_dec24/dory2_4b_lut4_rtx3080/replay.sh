#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
root="$HOME/hf-releases/dory-2.0-4b-spheremap-v3-lut4"
v="$HOME/.venvs/aletheia-gpu/bin/python3"
[[ ! -e "$root" || -z "$(ls -A "$root")" ]] || { echo "Expected an empty destination"; exit 1; }
mkdir -p "$root/.work"
sha256sum -c protocol.sha256
(cd "$HOME/hf-releases/dory-2.0-4b-spheremap-v2/tier2_cuda_metal_ih4" && sha256sum -c SHA256SUMS)
OMP_NUM_THREADS=2 "$v" -I -B checks.py
for arm in bf16 ih4; do bash gpu.sh decode "$arm"; done
for arm in bf16 ih4; do bash gpu.sh evaluate "$arm"; done
bash primary.sh
bash supplementary.sh
bash gpu.sh interleave all
"$v" -I -B analyse.py
