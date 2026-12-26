set -u
cd "$(dirname "$0")"
export CUDA_VISIBLE_DEVICES=""
P="$HOME/.venvs/aletheia-gpu/bin/python3"
for mode in A B C; do opts=(-I -B); case $mode in B) opts=(-I -O -B);; C) opts+=(-W error);; esac
for file in */verification/exact-scaling/test*.py;do
s=${file%%/*}
out=$mode-$s-$(basename "$file").log
arg=()
if [[ "$file" == *test_prepare_plan_integrity.py ]];then arg=(--plan-sha256 "$(sha256sum "$s/prereg_exact_scaling_plan_v2.json"|cut -d' ' -f1)");fi
"$P" "${opts[@]}" "$file" "${arg[@]}" >"$out" 2>&1
echo $? "$out"
done
done > overlay.rc
