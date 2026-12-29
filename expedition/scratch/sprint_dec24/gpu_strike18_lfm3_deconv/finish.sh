#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"/deliverable
export HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True PYTHONDONTWRITEBYTECODE=1
p="$HOME/.venvs/aletheia-gpu/bin/python3"
rel="$HOME/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv"
report=../ASTRA_GPU_STRIKE18_LFM3_REPORT.md
cmp ../weights.audit ../weights.final
sha256sum -c SHA256SUMS >../final_manifest.log
(cd "$rel"; sha256sum -c SHA256SUMS) >../final_release.log
grep -q 'cleanup_bytes 0' ../seal.log
grep -q 'post_exit_mib=2' ../seal.log
test "$(grep -c 'max_abs_logit_diff 0.0' ../seal.log)" -eq 4
{
    echo '# VERDICT: PROMOTE | LFM3-1.7B S+R'
    cat ../intro.tmp
    echo
    "$p" -I -B ../tables.py
    echo
    cat ../verification.tmp
    echo
    echo '[All gates passed](deliverable/results/audit.json). Local release at `~/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv/` with upstream license and notice. No upload or push. [Staged GPU](seal.log) matched four prefixes with zero difference and zero live bytes. All three R4 modes passed 11/11 tests and the staged CPU check. Strict apros returned 0/0. Project weight inventory unchanged at 1,750 paths.'
    echo
    echo "- Model SHA-256 $(jq -r .winner_sha256 results/storage.json) and release manifest ($(wc -l <"$rel/SHA256SUMS") verified) SHA-256 $(sha256sum "$rel/SHA256SUMS"|cut -d' ' -f1)"
    echo "- [Deliverable manifest](deliverable/SHA256SUMS), $(wc -l <SHA256SUMS) verified, SHA-256 $(sha256sum SHA256SUMS | cut -d' ' -f1)"
} > ../candidate.md
wc -l ../candidate.md
test "$(wc -l <../candidate.md)" -le 85
"$p" -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict ../candidate.md README.md "$rel/README.md"
mv ../candidate.md "$report"
"$p" -I -B "$HOME/Projects/expedition/scripts/verify_apros_gate.py" --dupes --strict "$report"
