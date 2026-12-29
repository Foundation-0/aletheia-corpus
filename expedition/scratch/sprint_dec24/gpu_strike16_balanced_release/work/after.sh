set -eu
while ! test -s ../refit.rc; do sleep 2; done
test "$(cat ../refit.rc)" = 0
rc=0
./run.sh results cold > ../cold.log 2>&1 || rc=$?
echo "$rc" > ../cold.rc
tail -15 ../cold.log
test "$rc" = 0
./check_stage.sh > ../staged_tests.log 2>&1
cat ../staged_tests.log results/test_cpu.stderr results/verify_gpu.stderr
python3 -I -B audit.py results > ../audit.log
HF_HUB_CACHE="$HOME/.cache/huggingface/hub" "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B card.py results > ../card.log 2>&1
tail -4 ../card.log
