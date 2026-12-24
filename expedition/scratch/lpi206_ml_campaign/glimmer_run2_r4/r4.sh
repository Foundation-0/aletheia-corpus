set -euo pipefail
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 OMP_NUM_THREADS=2; py="$HOME/.venvs/aletheia-gpu/bin/python3"
dir=../glimmer_run2_r4
for mode in A B C; do
 case $mode in
 A) opts=(-I -B);;
 B) opts=(-I -O -B);;
 C) opts=(-I -B -W error);;
 esac
 for test in dyadic_schur_cathedral staging vision; do
   log="$dir/$mode.$test"
   "$py" "${opts[@]}" -m unittest discover -v -s tests -p "test_$test.py" > "$log" 2>&1 || { cat "$log"; exit 1; }
   echo "$mode $test"; tail -4 "$log"
 done
 "$py" "${opts[@]}" scripts/rotation_probe.py > "$dir/$mode.probe"
done
sha256sum "$dir"/*.probe
cmp "$dir/A.probe" "$dir/B.probe"
cmp "$dir/A.probe" "$dir/C.probe"
