cd "$D/work"
export LEAN_PATH="$PWD" ELAN_TOOLCHAIN=leanprover/lean4:v4.37.1 LEAN_NUM_THREADS=2 TMPDIR="$PWD"
python3 -I -B "$G" --pool lean --wait-seconds 600 --exec --timeout-seconds 300 -- lean -j2 --run ../deliverable/miner/Probe.lean LubellRigidity/Arith.lean LubellRigidity.Arith > trial
head -7 trial|cut -c1-420
