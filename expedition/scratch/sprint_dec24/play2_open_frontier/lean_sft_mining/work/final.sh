set -eu
cd "$D/deliverable"
export TMPDIR="$D/work" HF_HUB_OFFLINE=1
python3 -I -B miner/build_init_lean_sft.py sample
python3 -I -B miner/build_init_lean_sft.py emit
bash ../work/recheck.sh >receipts/R4.log 2>&1 || { cat receipts/R4.log;exit 1; }
cat receipts/R4.log
