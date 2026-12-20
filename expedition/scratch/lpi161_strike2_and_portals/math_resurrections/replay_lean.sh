#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
prior="${1:-../../erdos_portal/peel_311_astra/lean}"
dest=$(mktemp -d)
trap 'rm -rf "$dest"' EXIT
export LEAN_PATH="$dest:$(cd "$prior" && lake env printenv LEAN_PATH)"
for name in Strike311 StrikeLocal; do
    lean +leanprover/lean4:v4.33.1 -o "$dest/$name.olean" "$name.lean"
    leanchecker +leanprover/lean4:v4.33.1 --fresh -v "$name"
    echo "$name fresh replay PASS"
done
