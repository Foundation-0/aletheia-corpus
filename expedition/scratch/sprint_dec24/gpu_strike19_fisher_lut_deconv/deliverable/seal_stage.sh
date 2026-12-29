#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
p="$HOME/.venvs/aletheia-gpu/bin/python3"
rel="$HOME/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2"
up="$HOME/.cache/huggingface/hub/models--LiquidAI--LFM3-1.7B/snapshots/f72dfe953f534820b0cbbbff63b003fd2d43ced5"
"$p" -I -B card.py
"$p" -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict README.md "$rel/README.md"
cmp "$up/LICENSE" "$rel/LICENSE"
cmp "$up/LICENSE" "$rel/NOTICE_UPSTREAM_LICENSE.txt"
test ! -e "$rel/__pycache__"
if grep -rlE --exclude='*.safetensors' '/home/|/Users/|[Ss]trike[ _-]?[0-9]|[Aa][Ss][Tt][Rr][Aa]_|[Ee]xpedition/|SOP-[0-9]|EXP-Q|W1[89]-|LPI-[0-9]|AUDIT-|CS-[0-9]|—' "$rel"; then
    exit 1
fi
for name in normal optimized warnings; do
    case $name in
        normal) opts=(-I -B);;
        optimized) opts=(-I -O -B);;
        warnings) opts=(-I -B -W error);;
    esac
    echo "test_cpu.py $name"
    "$p" "${opts[@]}" "$rel/test_cpu.py"
done
bash guard.sh "$rel/verify_gpu.py"
cd "$rel"
find . -type f ! -name SHA256SUMS -printf '%P\n' | LC_ALL=C sort | xargs -d '\n' sha256sum > SHA256SUMS
sha256sum -c SHA256SUMS
sha256sum SHA256SUMS
