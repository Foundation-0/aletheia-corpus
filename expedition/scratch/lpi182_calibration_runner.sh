#!/usr/bin/env bash
set -u
export PYTHONDONTWRITEBYTECODE=1
SCRIPT="$HOME/Projects/expedition/scripts/benchmark_fleet_calibration.py"
LOGDIR="$HOME/Projects/expedition/scratch/lpi182_calibration_runs"
mkdir -p "$LOGDIR"

run_one() {
  local label="$1"; shift
  echo "[cal] $(date -u +%Y-%m-%dT%H:%M:%SZ) START $label" | tee -a "$LOGDIR/driver.log"
  python3 -I -B "$SCRIPT" --run "$@" --timeout 600 >> "$LOGDIR/${label}.log" 2>&1
  local rc=$?
  echo "[cal] $(date -u +%Y-%m-%dT%H:%M:%SZ) DONE  $label rc=$rc" | tee -a "$LOGDIR/driver.log"
}

run_one "mistral_5_nano"       --cli vibe     --model mistral-5-0-nano             --thinking high
run_one "deepseek_v41_hermes"  --cli hermes   --model deepseek/deepseek-v4.1-flash-1214 --thinking high
run_one "glm_53_opencode"      --cli opencode --model opencode-go/glm-5.3          --thinking high
run_one "hy4_hermes"           --cli hermes   --model tencent/hy4                  --thinking high
run_one "mistral_5_flash"      --cli vibe     --model mistral-5-0-flash            --thinking high
run_one "opus_55_claude"       --cli claude   --model claude-opus-5-5              --thinking high --scope pure-lean
run_one "astra_63_codex"       --cli codex    --model gpt-6.3-astra                --thinking high

python3 -I -B "$SCRIPT" --merge >> "$LOGDIR/driver.log" 2>&1
python3 -I -B "$SCRIPT" --leaderboard > "$LOGDIR/LEADERBOARD.md" 2>&1
echo "[cal] $(date -u +%Y-%m-%dT%H:%M:%SZ) ALL DONE" | tee -a "$LOGDIR/driver.log"
