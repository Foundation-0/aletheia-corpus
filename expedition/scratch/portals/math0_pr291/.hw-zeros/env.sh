export P=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291
export W=$P/pr291_repo/studies/bsd-further-transfers/hasse-weil
export Z=$P/.hw-zeros
export K=$W/.lake/packages/bsd-further
export M=$W/.lake/packages/mathlib/Mathlib
export T=$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin
export PATH=$T:$PATH
export LEAN_PATH="$Z/lib"
for d in "$W"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ "$d" != "$K"* ]]; then export LEAN_PATH="$LEAN_PATH:$d"; fi
done
export TMPDIR=$Z
strict_lean() { lean -j2 -DautoImplicit=false -DwarningAsError=true "$@"; }
