export G="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
export P="$(dirname "$G")"
export W="$P/pr291_repo/studies/bsd-further-transfers/hasse-weil"
export M="$W/.lake/packages/mathlib/Mathlib"
export ELAN_TOOLCHAIN="$(cat "$W/lean-toolchain")"
export PATH="$HOME/.local/bin:$PATH"
export TMPDIR="$G"
export LEAN_PATH="$G:$P/.hw-realaxis:$P/.hw-zeros/lib"
for lib in "$W"/.lake/packages/*/.lake/build/lib/lean; do
  if [[ "$lib" != "$W/.lake/packages/bsd-further/"* ]]; then
    export LEAN_PATH="$LEAN_PATH:$lib"
  fi
done
strict_lean() { lean -j2 -DautoImplicit=false -DwarningAsError=true "$@"; }
