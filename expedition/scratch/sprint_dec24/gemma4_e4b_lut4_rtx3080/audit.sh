#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
project="$HOME/Projects/expedition"
stage="$HOME/hf-releases/gemma-4-e4b-it-spheremap-v3-lut4"
v="$HOME/.venvs/aletheia-gpu/bin/python3"
export HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
"$v" -I -B "$project/scripts/verify_apros_gate.py" FINDINGS.md --dupes --strict
test "$(wc -l < FINDINGS.md)" -le 35
if [[ -f "$stage/README.md" ]]; then
    "$v" -I -B "$project/scripts/verify_apros_gate.py" "$stage/README.md" --dupes --strict
    "$v" -I -B "$project/scripts/verify_apros_gate.py" "$stage/FINDINGS.md" --dupes --strict
    if [[ "${1:-}" == seal ]]; then
        (cd "$stage"
         find . -maxdepth 1 -type f ! -name SHA256SUMS -printf '%P\0' | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
         sha256sum -c SHA256SUMS)
        exit
    fi
    "$v" -I -B verify.py
    (cd "$stage"; sha256sum -c SHA256SUMS)
else
    test -z "$(ls -A "$stage")"
    "$v" -I -B -c 'import sys;sys.path.insert(0,".");import verify;verify.audit_data(verify.read("eval_nvml_receipt.json"))'
fi
test ! -e "$stage/.work"
find "$project" -type f \( -iname '*.safetensors' -o -iname '*.pt' -o -iname '*.bin' \) -print >weights.after.txt
LC_ALL=C comm -13 <(LC_ALL=C sort weights.before.txt) <(LC_ALL=C sort weights.after.txt) > weights.added.txt
echo "WEIGHTS=$(wc -l < weights.added.txt)"
test ! -s weights.added.txt
nvidia-smi --id=0 --query-gpu=memory.used --format=csv,noheader,nounits >final.mib
echo "Post-exit $(cat final.mib) MiB"
test "$(cat final.mib)" -lt 50
