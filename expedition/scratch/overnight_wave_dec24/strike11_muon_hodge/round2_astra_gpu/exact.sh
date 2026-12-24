set -e
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1
for mode in "-I -B" "-I -O -B" "-I -B -W error"; do
    "$HOME/.venvs/aletheia-gpu/bin/python3" $mode package/verify_muon_hodge_exact_q.py > "mode$mode.out" 2>"mode$mode.err"
    test ! -s "mode$mode.err"
    cmp "mode$mode.out" revised.out
    sha256sum "mode$mode.out"
done
