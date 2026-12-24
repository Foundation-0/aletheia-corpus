export P=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portals/math0_pr291
export D=$P/pr291_repo/studies/bsd-further-transfers/hasse-weil
export U=$P/.hw-parity
export K=$D/.lake/packages/bsd-further
export M=$D/.lake/packages/mathlib/Mathlib
export T=$HOME/.elan/toolchains/leanprover--lean4---v4.34.1/bin
export PATH=$T:$PATH
export LEAN_PATH="$U/lib"
for d in "$D"/.lake/packages/*/.lake/build/lib/lean; do if [[ "$d" != "$K"* ]]; then export LEAN_PATH="$LEAN_PATH:$d"; fi; done
export TMPDIR=$U
