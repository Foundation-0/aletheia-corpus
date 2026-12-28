export CUDA_VISIBLE_DEVICES="" OMP_NUM_THREADS=2
set -eu
cd deliverable/lean
printf 'Lean 4.37.1\n'
for module in Lower Upper; do
  echo "lake build --wfail && lake env leanchecker --fresh $module"
  lake build --wfail && lake env "$HOME/.local/bin/leanchecker" --fresh "$module" || { rc=$?; echo "FAILED exit $rc"; exit "$rc"; }
  echo "$module build and fresh replay exit 0"
done
