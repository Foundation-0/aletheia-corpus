#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=3 OPENBLAS_NUM_THREADS=1
p="$HOME/.venvs/aletheia-gpu/bin/python3"
dir="$HOME/hf-releases/qwen3.5-9b-spheremap-v2/tier2_cuda_metal_ih4"
if [[ ${INVENTORY_SCANNED:-0} != 1 ]]; then bash scan.sh; fi
for m in base opt warn; do
  flags=(-I -B)
  if [[ $m == opt ]]; then flags=(-I -O -B); elif [[ $m == warn ]]; then flags+=(-W error); fi
  "$p" "${flags[@]}" seal.py "$m"
  "$p" "${flags[@]}" findings.py > "report-$m.log"
  cmp report-base.log "report-$m.log"
done
"$p" -I -B finalize.py
(cd "$dir" && sha256sum --check SHA256SUMS)
python3 -I -B "$HOME/Projects/expedition/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --timeout-seconds 30 -- nvidia-smi --id=0 --query-gpu=memory.used --format=csv,noheader,nounits > final.mib
test "$(cat final.mib)" -lt 50
cat final.mib
