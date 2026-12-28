set -eu
cd deliverable/lean
dest=$TMPDIR/core
mkdir -p "$dest"
cp --reflink=never -r "$(lean --print-prefix)/lib/lean"/Init{,.*} "$dest/"
export LEAN_PATH="$PWD/.lake/build/lib/lean:$dest"
python3 ../../guard.py "$HOME/.local/bin/leanchecker" --fresh -v Astra
