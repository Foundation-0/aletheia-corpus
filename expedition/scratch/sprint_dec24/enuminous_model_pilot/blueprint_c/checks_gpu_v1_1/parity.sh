set -euo pipefail
export CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1
P=[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3
C=checks_gpu_v1_1
date -u -Ins
sha256sum -c SHA256SUMS_C_v1_1
for mode in normal opt werror; do
  case "$mode" in
    normal) flags=(-I -B);;
    opt) flags=(-I -O -B);;
    werror) flags=(-I -B -W error);;
  esac
  echo "CPU ${flags[*]} full=True"
  time "$P" "${flags[@]}" pilot_c_stage1_v1_1.py --dry-run > "$C/$mode.json"
  time "$P" "${flags[@]}" zoo_replay_c_v1_1.py --fixtures > "$C/zoo_$mode.json"
  cmp "checks/normal.json" "$C/$mode.json"
  cmp "checks/zoo_normal.json" "$C/zoo_$mode.json"
  sha256sum "$C/$mode.json" "$C/zoo_$mode.json"
done
date -u -Ins
echo "R4 full payload 3/3 and Zoo fixtures 3/3 PASS"
