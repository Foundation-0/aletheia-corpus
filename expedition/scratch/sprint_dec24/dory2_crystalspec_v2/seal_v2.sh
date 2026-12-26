#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
export TRITON_CACHE_DIR=/tmp/triton_dory_v2 TOKENIZERS_PARALLELISM=false
p="$HOME/.venvs/aletheia-gpu/bin/python3"
v="$HOME/hf-releases/Dory-2.0-4B-CrystalSpec-v2"
test -d "$v"
export PATH="$HOME/.venvs/aletheia-gpu/bin:$PATH"
test -z "$(find "$v" \( -type l -o -name __pycache__ -o -name '*.pyc' \) -print -quit)"
grep -Fq 'R4 CPU 3/3 PASS' surgical_r4.log
grep -Eq '^EXIT_VRAM_MIB=([0-9]|[1-4][0-9])$' verify.log
"$p" -I -B card.py
"$p" -I -B ../../../scripts/verify_apros_gate.py --dupes "$v/README.md" | tee apros.log
(
    cd "$v"
    find . -type f ! -name SHA256SUMS -print0 | LC_ALL=C sort -z | xargs -0 sha256sum > SHA256SUMS
    sha256sum -c SHA256SUMS
)
"$HOME/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh" --type model \
    --repo ahrazzle/Dory-2.0-4B-CrystalSpec-v2 --dir "$v" \
    --message "Upload Dory 2.0-4B CrystalSpec v2" --dry-run | tee dry_run.log
grep -Fq 'DRY_RUN_COMPLETE=PASS' dry_run.log
