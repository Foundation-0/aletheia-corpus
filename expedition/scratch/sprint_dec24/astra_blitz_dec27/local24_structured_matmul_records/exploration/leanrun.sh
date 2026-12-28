#!/usr/bin/env bash
set -eu
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2 LEAN_NUM_THREADS=2
python3 -I -B proof.py > proof.lean
cat head.lean stages body.lean proof.lean >deliverable/Symmetric.lean
mkdir -p leanrun
cp deliverable/{Symmetric.lean,lakefile.toml,lean-toolchain} leanrun/
cd leanrun
lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh Symmetric
