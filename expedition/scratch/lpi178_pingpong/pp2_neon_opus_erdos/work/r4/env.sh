export ELAN_TOOLCHAIN=leanprover/lean4:v4.36.0
REPO=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/portal_lsernau_abc_lean/repo
BASE_LP=$(lake --dir "$REPO" env sh -c 'echo "$LEAN_PATH"')
R4=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi178_pingpong/pp2_neon_opus_erdos/work/r4
export LEAN_PATH="$R4/build:$BASE_LP"
