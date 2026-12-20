export P=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291
export W=$P/pr291_repo/studies/bsd-further-transfers/hasse-weil
export Z=$P/.hw-zeros
export R=$P/.hw-realaxis
export M=$W/.lake/packages/mathlib/Mathlib
export ELAN_TOOLCHAIN=$(cat "$W/lean-toolchain")
export PATH=$HOME/.local/bin:$PATH
export LEAN_PATH="$R:$Z/lib"
for d in "$W"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ "$d" != "$W/.lake/packages/bsd-further"* ]]; then export LEAN_PATH="$LEAN_PATH:$d"; fi
done
export TMPDIR=$R
strict_lean() { lean -j2 -DautoImplicit=false -DwarningAsError=true "$@"; }
