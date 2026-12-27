#!/usr/bin/env bash
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
export CUDA_VISIBLE_DEVICES=""
export WEIGHTS=0

PUB="$HOME/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh"

echo "=== PUBLISHING ahrazzle/Spark-X2.6-4B-SphereMap-v2-CUDA-Metal-IH4 ==="
"$PUB" \
  --type model \
  --repo "ahrazzle/Spark-X2.6-4B-SphereMap-v2-CUDA-Metal-IH4" \
  --dir "$HOME/hf-releases/spark-x2.6-4b-spheremap-v2/tier2_cuda_metal_ih4" \
  --message "Upload verified Spark X2.6 4B SphereMap-v2 CUDA/Metal IH4 (2.19 GiB, PPL 42.17, Apache-2.0)" \
  --sha256 "c4f277d3641f18db399a2f04814163026f6a0563661842ac4941a91b010eb9c9" \
  --collection "ahrazzle/siliquant-stratified-lattice-quantized-llms-6b060e6988afd65942cd7768" \
  --note "Spark X2.6 4B SphereMap-v2 CUDA/Metal IH4 (2.19 GiB, PPL 42.17, 84.0% top-1 vs BF16)"

hf collections add-item "ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008" \
  "ahrazzle/Spark-X2.6-4B-SphereMap-v2-CUDA-Metal-IH4" model \
  --note "Spark X2.6 4B SphereMap-v2 CUDA/Metal IH4 (2.19 GiB, PPL 42.17)" --exists-ok

echo "=== SPARK X2.6 4B TIER 2 PUBLISHED & VERIFIED LIVE ==="
