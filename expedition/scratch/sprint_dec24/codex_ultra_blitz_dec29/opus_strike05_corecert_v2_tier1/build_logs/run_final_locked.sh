#!/bin/bash
set -u
WD=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/codex_ultra_blitz_dec29/opus_strike05_corecert_v2_tier1
exec 9>>"$HOME/.cache/aletheia-pools/lean.lock"
flock 9
echo "lock acquired $(date -u +%FT%TZ)"
bash "$WD/build_logs/final.sh" "$WD"
echo "FINAL_DONE rc=$?"
