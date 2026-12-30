export CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1
export ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1
packages="${MATHLIB_PACKAGES:-[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/bsd_further_1337/repo/.lake/packages}"
export LEAN_PATH=.
for d in "$packages"/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
