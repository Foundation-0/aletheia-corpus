set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")"
export GIT_NO_LAZY_FETCH=1 GIT_OPTIONAL_LOCKS=0
export PATH="$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin:$PATH"
unset LEAN_SYSROOT
A="$HOME/Projects/expedition/scratch/portal_lsernau_abc_lean/repo"
M="$HOME/Projects/expedition/publish/math0"
D7="$(realpath ../../door7_cross_repo_convergence/checks)"
build="$PWD/.build"
export TMPDIR="$build"
export LEAN_PATH="$build:$A/.lake/build/lib/lean"
for d in "$A"/.lake/packages/*/.lake/build/lib/lean; do LEAN_PATH="$LEAN_PATH:$d"; done
mkdir -p "$build"
