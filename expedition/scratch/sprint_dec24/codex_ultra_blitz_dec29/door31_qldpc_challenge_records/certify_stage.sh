#!/bin/bash
set -euo pipefail
export CUDA_VISIBLE_DEVICES="" OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHON_CPU_COUNT=2
base="$PWD"
export PATH="$base/.bin:$PATH"
slug="$1"
py="$base/official/.venv/bin/python"
r="$base/receipts/$slug"
cd "$base/.runs/$slug"
mkdir -p "$r/proof"
"$py" verify/sat_certify.py "codes/$slug.json" --proof "$r/proof" --ladder --json > "$r/cert.json"
"$py" "$base/package_candidate.py" "$slug"
"$py" verify/replay_proofs.py "$slug" --json > "$r/replay.log"
git add "codes/$slug.json" "notes/$slug.md" "certs/$slug.json" "circuits/$slug/memory_x.stim" "circuits/$slug/memory_z.stim"
git -c user.name='Local verification' -c user.email='local@invalid.example' -c commit.gpgsign=false commit -qm "$(cat "$base/drafts/$slug.title.txt")"
git rev-parse HEAD > "$r/local_commit.txt"
git diff --name-only pin/main...HEAD > "$r/paths.txt"
git diff --check pin/main...HEAD
test "$(wc -l < "$r/paths.txt")" = 5
