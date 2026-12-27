#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
export CUDA_VISIBLE_DEVICES=""
export WEIGHTS=0

PUB="$HOME/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh"

echo "=== [1/2] PUBLISHING ahrazzle/Dory-2.0-4B-SphereMap-v2-CUDA-Metal-IH4 ==="
"$PUB" \
  --type model \
  --repo "ahrazzle/Dory-2.0-4B-SphereMap-v2-CUDA-Metal-IH4" \
  --dir "$HOME/hf-releases/dory-2.0-4b-spheremap-v2/tier2_cuda_metal_ih4" \
  --message "Upload verified Dory 2.0 4B SphereMap-v2 CUDA/Metal IH4 (2.64 GiB, PPL 29.42, OpenMDW 1.1)" \
  --sha256 "3377146a79f1c5d6d32f5d5a4450682f58d6104c5f26f654d1516bb7ce9b2dc9" \
  --collection "ahrazzle/siliquant-stratified-lattice-quantized-llms-6b060e6988afd65942cd7768" \
  --note "Dory 2.0 4B SphereMap-v2 Tier-2 CUDA/Metal IH4 (2.64 GiB, PPL 29.42, 73.9% top-1 vs CrystalSpec-v2)"

hf collections add-item "ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008" \
  "ahrazzle/Dory-2.0-4B-SphereMap-v2-CUDA-Metal-IH4" model \
  --note "Dory 2.0 4B SphereMap-v2 CUDA/Metal IH4 (2.64 GiB, PPL 29.42)" --exists-ok

echo "=== [2/2] PUBLISHING ahrazzle/Dory-2.0-4B-SphereMap-v2-ANE-SM86 ==="
"$PUB" \
  --type model \
  --repo "ahrazzle/Dory-2.0-4B-SphereMap-v2-ANE-SM86" \
  --dir "$HOME/hf-releases/dory-2.0-4b-spheremap-v2/tier1_ane_sm86" \
  --message "Upload verified Dory 2.0 4B SphereMap-v2 ANE/SM86 (2.64 GiB, PPL 32.99, OpenMDW 1.1)" \
  --sha256 "3e774a3fd1aaa45c329df690f08748588bcf9820853502697eec2cec049b5957" \
  --collection "ahrazzle/siliquant-stratified-lattice-quantized-llms-6b060e6988afd65942cd7768" \
  --note "Dory 2.0 4B SphereMap-v2 Tier-1 ANE/SM86 Q15.16-safe (2.64 GiB, PPL 32.99)"

echo "=== BOTH DORY 2.0 4B BUNDLES PUBLISHED & VERIFIED LIVE ==="
