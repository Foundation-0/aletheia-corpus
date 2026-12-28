#!/usr/bin/env bash
set -euo pipefail
"$HOME/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh" --dry-run \
  --type model --repo ahrazzle/Dory-2.0-4B-SphereMap-v4-LUT4 \
  --dir "$HOME/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4" \
  --message "Add v4-Turbo CUDA graphs and verified suffix prompt lookup" \
  --sha256 58042494b1ed744d2aa2bf0e50cb095127e6d30e18afe3cb06068e13ecdfccee \
  --collection ahrazzle/best-in-class-custom-stack-6b09fd348ec8b911eb469008 \
  --note "Dory 2.0 4B SphereMap v4-Turbo. Greedy CUDA decode with optional zero-weight prompt lookup."
