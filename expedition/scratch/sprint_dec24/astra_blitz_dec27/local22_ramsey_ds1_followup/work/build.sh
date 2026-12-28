#!/bin/bash
export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
cd deliverable
lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh SquareClique
