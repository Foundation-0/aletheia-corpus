set -eu
cd "$(dirname "$0")"
p=verify_portal690_nibbling_ops.py
python3 -I -B "$p" > PORTAL690_CERT.json
for flags in '-I -O -B' '-I -B -W error'; do
 python3 $flags "$p" > parity.tmp
 cmp PORTAL690_CERT.json parity.tmp
done
rm parity.tmp
sha256sum PORTAL690_CERT.json interpose_p690.json
