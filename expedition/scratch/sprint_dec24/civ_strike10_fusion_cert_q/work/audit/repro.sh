set -eu
export CUDA_VISIBLE_DEVICES=""
sha256sum -c SHA256SUMS
python3 -I -B check_fusion_certificate.py --all
python3 -I -B mutation_tests.py
python3 -I -B fusion_cert_engine.py
sha256sum -c SHA256SUMS

status=0
python3 -I -B check_fusion_certificate.py --all --unbound || status=$?
test "$status" -eq 5

set -eu
export CUDA_VISIBLE_DEVICES=""
out=$(mktemp -d)
trap 'rm -f "$out/base" "$out/opt" "$out/strict" && rmdir "$out"' EXIT
python3 -I -B check_fusion_certificate.py --all --json > "$out/base"
python3 -I -O -B check_fusion_certificate.py --all --json > "$out/opt"
python3 -I -B -W error check_fusion_certificate.py --all --json > "$out/strict"
cmp "$out/base" "$out/opt"
cmp "$out/base" "$out/strict"
sha256sum "$out/base" "$out/opt" "$out/strict"
