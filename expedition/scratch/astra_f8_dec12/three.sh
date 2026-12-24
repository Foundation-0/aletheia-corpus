set -eu
export PYTHONDONTWRITEBYTECODE=1 WEIGHTS=0
cd "$F"
for s in "$@"; do
 for mode in plain opt strict; do
   case $mode in plain) flags='-I -B';; opt) flags='-I -O -B';; strict) flags='-I -B -W error';; esac
   "$HOME/.venvs/aletheia-gpu/bin/python3" $flags "$s".py > "$s.$mode.log"
   cmp "$s.plain.log" "$s.$mode.log"
   sha256sum "$s.$mode.log"
 done
done
