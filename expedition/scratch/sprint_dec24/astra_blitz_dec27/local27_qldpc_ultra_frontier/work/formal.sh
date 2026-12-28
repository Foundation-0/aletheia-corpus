set -euo pipefail
export LEAN_NUM_THREADS=1 OMP_NUM_THREADS=2 CUDA_VISIBLE_DEVICES=""
cd deliverable/lean
lean --version
lake build --wfail >../../work/build.log 2>&1 || { tail -50 ../../work/build.log; exit 1; }
echo "lake build --wfail RC=0"
lake env "$HOME/.local/bin/leanchecker" --fresh -v CyclicChecks >../../work/replay.log 2>&1 || { tail -20 ../../work/replay.log; exit 2; }
echo "fresh RC=0"
