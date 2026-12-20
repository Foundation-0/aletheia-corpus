#!/usr/bin/env bash
set -u
export PYTHONDONTWRITEBYTECODE=1
cd "$HOME/Projects/expedition" || exit 1
OUT_DIR="$HOME/Projects/expedition/scratch/lpi182_calibration_runs"
SUMMARY="$OUT_DIR/DEEPSEEK_CLI_SHOOTOUT.md"

run_one() {
  local label="$1"
  local cli="$2"
  local model="$3"
  local logfile="$OUT_DIR/shootout_${label}.log"
  echo "=== START ${label} (${cli} / ${model}) @ $(date -u +%Y-%m-%dT%H:%M:%SZ) ==="
  local t0 t1 elapsed rc
  t0=$(date +%s)
  python3 -I -B "$HOME/Projects/expedition/scripts/benchmark_fleet_calibration.py" \
    --run --cli "$cli" --model "$model" --thinking high --timeout 600 \
    > "$logfile" 2>&1
  rc=$?
  t1=$(date +%s)
  elapsed=$((t1 - t0))
  echo "=== END ${label} rc=${rc} wall=${elapsed}s ==="
  grep -E "^(P[1-5]_|OVERALL:)" "$logfile" || tail -n 15 "$logfile"
  echo ""
}

{
  echo "# DeepSeek v4.1 Flash CLI Wall-Time Shootout (LPI-190)"
  echo "Date UTC: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
  echo "Baseline already recorded: hermes / deepseek/deepseek-v4.1-flash-1214 = 138/138 (5/5 PASS) in 198.1s"
  echo ""
} > "$SUMMARY"

for entry in \
  "opencode_go|opencode|opencode-go/deepseek-v4.1-flash" \
  "opencode_free|opencode|opencode/deepseek-v4.1-flash-free" \
  "commandcode|commandcode|deepseek/deepseek-v4.1-flash"
do
  IFS='|' read -r label cli model <<< "$entry"
  run_one "$label" "$cli" "$model" >> "$SUMMARY" 2>&1
done

python3 -I -B "$HOME/Projects/expedition/scripts/benchmark_fleet_calibration.py" --merge >> "$SUMMARY" 2>&1
echo "SHOOTOUT_DONE" >> "$SUMMARY"
