#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
export HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True
stage="$HOME/hf-releases/dory-2.0-4b-spheremap-v3-lut4"
gate="$HOME/Projects/expedition/scripts/verify_apros_gate.py"
for card in "$stage/README.md" "$stage/FINDINGS.md" FINDINGS.md METHOD.md; do
  python3 -I -B "$gate" "$card" --dupes --strict
  if grep -niE '—|&mdash|/home/|notably|importantly|worth noting|at its core|i would say|right shape|right design|step in the right direction|no shame|that is okay' "$card"; then exit 1; fi
done
test "$(wc -l < FINDINGS.md)" -le 35
cmp FINDINGS.md "$stage/FINDINGS.md"
cmp eval_nvml_receipt.json "$stage/eval_nvml_receipt.json"
test ! -e "$stage/.work"
"$HOME/.venvs/aletheia-gpu/bin/python3" -I -B verify_bundle.py "$stage"
(
 cd "$stage"
 sums=$(mktemp ../.dory-checksums.XXXXXXXX)
 trap 'rm -f "$sums"' EXIT
 find . -type f ! -name SHA256SUMS -printf '%P\0' | LC_ALL=C sort -z | xargs -0 sha256sum > "$sums"
 chmod 644 "$sums"
 mv "$sums" SHA256SUMS
 sha256sum -c SHA256SUMS
)
expected=$(python3 -I -B -c 'import json; r=json.load(open("eval_nvml_receipt.json")); print(json.load(open("build-"+r["decision"]["winner"]+".json"))["sha256"])')
test "$(awk '$2=="model.safetensors"{print $1}' "$stage/SHA256SUMS")" = "$expected"
# The dry run performs a read-only identity check before it exits.
HF_HUB_OFFLINE=0 bash "$HOME/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh" --type model \
 --dir "$stage" --repo ahrazzle/Dory-2.0-4B-SphereMap-v3-LUT4 --sha256 "$expected" \
 --message 'Verify local Dory 2.0 4B SphereMap v3 checkpoint' --dry-run
