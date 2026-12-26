set -eu
cd "$F"
for mode in a b c; do
case "$mode" in a) set -- -I -B;; b) set -- -I -O -B;; c) set -- -I -B -W error;; esac
python3 "$@" verify.py > "$D/$mode.json"
sha256sum "$D/$mode.json"
done
cmp "$D/a.json" "$D/b.json"
cmp "$D/b.json" "$D/c.json"
cp "$D/a.json" "$D/ERDOS_142_28_CERT.json"
