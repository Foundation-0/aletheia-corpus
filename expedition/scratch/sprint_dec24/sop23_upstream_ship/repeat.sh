set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1 CUDA_VISIBLE_DEVICES="" WEIGHTS=0
py="$HOME/.venvs/aletheia-gpu/bin/python3"
for opts in '-I -B' '-I -O -B' '-I -B -W error'; do
 {
 for f in checks/{hkv,v1,mxfp8}.py; do "$py" $opts "$f"; done
 "$py" $opts checks/packed.py audit/Superintelligence-4 base
 "$py" $opts checks/packed.py audit/Superintelligence-4/src fixed
 (cd audit/Superintelligence-4/src; "$py" $opts -c 'import sys,unittest; sys.path.insert(0,"."); unittest.main(module="test_model")')
 } > "results/run${opts// /}.txt"
done
sha256sum results/run*.txt
cmp results/run-I-B.txt results/run-I-O-B.txt
cmp results/run-I-B.txt results/run-I-B-Werror.txt
cat results/run-I-B.txt
