#!/bin/bash
set -euo pipefail
p="$HOME/.venvs/aletheia-gpu/bin/python3"
dir="$HOME/hf-releases/gemma-4-e4b-it-spheremap-v2/tier2_cuda_metal_ih4"
for m in base opt warn; do
  flags=(-I -B)
  if [[ $m == opt ]]; then flags=(-I -O -B); elif [[ $m == warn ]]; then flags+=(-W error); fi
  bash guard.sh env OMP_NUM_THREADS=3 OPENBLAS_NUM_THREADS=1 "$p" "${flags[@]}" seal.py "$m"
done
bash guard.sh bash audit.sh
bash guard.sh "$p" -I -B finalize.py
bash guard.sh bash -c 'cd "$1" && LC_ALL=C sort --check -k2 SHA256SUMS && sha256sum -c SHA256SUMS' _ "$dir"
bash guard.sh nvidia-smi --id=0 --query-gpu=memory.used --format=csv,noheader,nounits > final.mib
test "$(cat final.mib)" -lt 50
cat final.mib
