set -eu
export PYTHONDONTWRITEBYTECODE=1 WEIGHTS=0
cd "$F/wt"; git rev-parse HEAD
P=$HOME/.venvs/aletheia-gpu/bin/python3
ulimit -v 800000
for m in plain opt warnings;do
  case $m in plain) flags='-I -B';; opt) flags='-I -O -B';; warnings) flags='-I -B -W error';; esac
  for s in results/bec-matched-triangle-factors/check_pools.py results/filipin-fujita-jurasic-triangular-dn-quadruples/check_inert.py results/shifted-lonely-runner-counterexamples/check_ma_profile.py results/six-speed-spectrum/test_fields.py results/oravcova-sotak/check_packing.py docs/conway-99-crossings/check_all.py; do
    echo "$s"
    "$P" $flags "$s"
  done > "$F/$m.log"
  cmp "$F/plain.log" "$F/$m.log"
  sha256sum "$F/$m.log"
done
for s in results/filipin-fujita-jurasic-triangular-dn-quadruples/verify.py results/oravcova-sotak/verify.py 'results/shifted-lonely-runner-counterexamples/verify.py --quick'; do
 echo "$s"; "$P" -I -B $s
done
