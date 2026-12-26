set -euo pipefail
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
for opt in "-I -B" "-I -O -B" "-I -B -W error"; do
  dest="exact/$(echo "$opt" | tr -d ' -')"
  python3 $opt "$1" > "$dest.out" 2> "$dest.err"
  test ! -s "$dest.err"
  cmp exact/IB.out "$dest.out"
done
sha256sum exact/*.out
cat exact/IB.out
