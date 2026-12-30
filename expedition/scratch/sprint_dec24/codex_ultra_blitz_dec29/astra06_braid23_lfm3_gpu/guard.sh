#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
sha256sum -c PREREGISTRATION.sha256
export OMP_NUM_THREADS=3 OPENBLAS_NUM_THREADS=1 HF_HUB_DISABLE_PROGRESS_BARS=1 TOKENIZERS_PARALLELISM=false PYTHONUNBUFFERED=1
if pgrep -x 'lake|leanchecker'; then echo "K06 busy" >&2; exit 75; else test "$?" -eq 1; fi
echo "K06 $(date -u +%FT%TZ) no lake or leanchecker, $*"
rc=0
time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True HF_HUB_OFFLINE=1 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 1800 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B "$@" || rc=$?
for i in {1..20}; do
  used=$(nvidia-smi --id=0 --query-gpu=memory.used --format=csv,noheader,nounits)
  if ((used<50)); then break; fi
  sleep 0.25
done
echo "post_exit_mib=$used rc=$rc"
test "$used" -lt 50
exit "$rc"
