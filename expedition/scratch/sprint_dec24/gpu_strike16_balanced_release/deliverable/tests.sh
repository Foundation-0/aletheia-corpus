#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
P="$HOME/.venvs/aletheia-gpu/bin/python3"
export HF_HUB_CACHE="$HOME/.cache/huggingface/hub" HF_DATASETS_OFFLINE=1
export TMPDIR="$(realpath ..)/work" OMP_NUM_THREADS=2 HF_HUB_OFFLINE=1
mkdir -p "$TMPDIR"
for mode in '-I -B' '-I -O -B' '-I -B -W error'; do
    echo "$mode"
    read -ra flags <<< "$mode"
    "$P" "${flags[@]}" test_invariants.py
done
