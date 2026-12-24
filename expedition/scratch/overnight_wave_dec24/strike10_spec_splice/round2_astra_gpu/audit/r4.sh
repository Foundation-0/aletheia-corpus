set -eu
export CUDA_VISIBLE_DEVICES='' HF_HUB_OFFLINE=1
for mode in "-I -B" "-I -O -B" "-I -B -W error"; do
  label=$(echo "$mode" | tr -d ' -')
  "$HOME/.venvs/aletheia-gpu/bin/python3" $mode "$1" > "audit/$2$label.out" 2>"audit/$2$label.err"
  test ! -s "audit/$2$label.err"
  sha256sum "audit/$2$label.out"
  cmp "audit/$2IB.out" "audit/$2$label.out"
done
