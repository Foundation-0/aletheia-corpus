set -eu
out=$(dirname "$0")
python3 -I -B verify_abc_witt_wall.py >"$out/r4.1"
python3 -I -O -B verify_abc_witt_wall.py >"$out/r4.2"
python3 -I -B -W error verify_abc_witt_wall.py >"$out/r4.3"
cmp "$out/r4.1" "$out/r4.2"
cmp "$out/r4.1" "$out/r4.3"
sha256sum "$out"/r4.[123]
