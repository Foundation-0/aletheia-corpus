#!/usr/bin/env bash
# W28 LPI-239 Tidepool v2.6c contention-free benchmark.
# Root-cause fix: g_use_simd=true added to interleaved_pilot (was defaulting to
# false, forcing scalar kernels) and compute-only time charging (stream.batch
# excluded from timed region, matching profile_run methodology).
set -euo pipefail

PILOT=[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26b_pilot
W28=[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/stage3b_v26c_lock
BIN=[REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool
FROZEN=$PILOT/tidepool_v26b_frozen
DATA=[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/r3/MANIFEST.json
SEED=23901

mkdir -p "$W28"



mark() { echo "$(date +%s.%N) $1" | tee -a "$W28/phase_times.txt"; }

mark "start"
sha256sum "$BIN" | tee "$W28/binary_sha256_before.txt"
sha256sum "$FROZEN" | tee "$W28/frozen_sha256_before.txt"

# ---------- (a) 64-step idle micro-profiles on the v2.6c binary ----------
"$BIN" --self-test-v2 > "$W28/self-test-v2.json"
mark "phase_a_start"
"$BIN" --mode profile --arm tidepool --threads 4 --seed $SEED --data "$DATA" \
  --out "$W28/profiles" --receipt "$W28/profiles/receipt_v25_ref.json" \
  --profile-steps 64 --v25 2>&1 | tail -1
"$BIN" --mode profile --arm tidepool --threads 4 --seed $SEED --data "$DATA" \
  --out "$W28/profiles" --receipt "$W28/profiles/receipt_v26.json" \
  --profile-steps 64 --v26 2>&1 | tail -1
"$BIN" --mode profile --arm tidepool --threads 4 --seed $SEED --data "$DATA" \
  --out "$W28/profiles" --receipt "$W28/profiles/receipt_no_orth.json" \
  --profile-steps 64 --v26 --v26-no-orth-bypass 2>&1 | tail -1
"$BIN" --mode profile --arm ar --threads 4 --seed $SEED --data "$DATA" \
  --out "$W28/profiles" --receipt "$W28/profiles/receipt_ar.json" \
  --profile-steps 64 --v26 2>&1 | tail -1
mark "phase_a_end"

# ---------- (b) equal-wall-clock 30s/arm interleaved pilot ----------
mark "phase_b_pilot_start"
"$BIN" --mode interleaved-pilot --arm all --threads 4 --seed $SEED --data "$DATA" \
  --out "$W28/interleaved" --receipt "$W28/interleaved.json" \
  --slice-seconds 20.0 --slices 11 --v26 2>&1 | tail -2
mark "phase_b_pilot_end"

# sequential 30s v2.5_ref control (wall-clock capped profile mode + save-ckpt)
mark "phase_b_v25_start"
"$FROZEN" --mode profile --arm tidepool --threads 4 --seed $SEED --data "$DATA" \
  --out "$W28/v25_control" --receipt "$W28/v25_control/receipt.json" \
  --profile-steps 100000 --slice-seconds 220.0 --save-ckpt "$W28/v25_control/ckpt" \
  --v25 2>&1 | tail -1
mark "phase_b_v25_end"

# held-out evaluation of all 4 pilot checkpoints, sequentially
mark "phase_b_eval_start"
"$BIN" --mode evaluate --arm tidepool --threads 4 --seed $SEED --data "$DATA" \
  --checkpoint wall --precision fp32 --out "$W28/interleaved/v26" \
  --receipt "$W28/eval_pilot_v26c_full_fp32.json" --v26 2>&1 | tail -1
"$BIN" --mode evaluate --arm tidepool --threads 4 --seed $SEED --data "$DATA" \
  --checkpoint wall --precision w4 --out "$W28/interleaved/v26" \
  --receipt "$W28/eval_pilot_v26c_full_w4.json" --v26 2>&1 | tail -1
"$BIN" --mode evaluate --arm tidepool --threads 4 --seed $SEED --data "$DATA" \
  --checkpoint wall --precision fp32 --out "$W28/interleaved/no_orth" \
  --receipt "$W28/eval_pilot_v26c_no_orth_fp32.json" --v26 --v26-no-orth-bypass 2>&1 | tail -1
"$BIN" --mode evaluate --arm tidepool --threads 4 --seed $SEED --data "$DATA" \
  --checkpoint wall --precision w4 --out "$W28/interleaved/no_orth" \
  --receipt "$W28/eval_pilot_v26c_no_orth_w4.json" --v26 --v26-no-orth-bypass 2>&1 | tail -1
"$BIN" --mode evaluate --arm ar --threads 4 --seed $SEED --data "$DATA" \
  --checkpoint wall --precision fp32 --out "$W28/interleaved/ar" \
  --receipt "$W28/eval_pilot_ar_ref_fp32.json" 2>&1 | tail -1
"$BIN" --mode evaluate --arm ar --threads 4 --seed $SEED --data "$DATA" \
  --checkpoint wall --precision w4 --out "$W28/interleaved/ar" \
  --receipt "$W28/eval_pilot_ar_ref_w4.json" 2>&1 | tail -1
"$BIN" --mode evaluate --arm tidepool --threads 4 --seed $SEED --data "$DATA" \
  --checkpoint wall --precision fp32 --out "$W28/v25_control/ckpt" \
  --receipt "$W28/eval_pilot_v25_ref_fp32.json" --v25 2>&1 | tail -1
"$BIN" --mode evaluate --arm tidepool --threads 4 --seed $SEED --data "$DATA" \
  --checkpoint wall --precision w4 --out "$W28/v25_control/ckpt" \
  --receipt "$W28/eval_pilot_v25_ref_w4.json" --v25 2>&1 | tail -1
mark "phase_b_eval_end"

# G5 certificate replay for the three Tidepool checkpoints (AR unsupported)
mark "phase_b_g5_start"
"$BIN" --mode replay --arm tidepool --threads 4 --seed $SEED --data "$DATA" \
  --checkpoint wall --precision fp32 --out "$W28/interleaved/v26" \
  --receipt "$W28/replay_pilot_v26c_full.json" --v26 2>&1 | tail -1 \
  || echo "replay v26c_full failed (non-fatal)"
"$BIN" --mode replay --arm tidepool --threads 4 --seed $SEED --data "$DATA" \
  --checkpoint wall --precision fp32 --out "$W28/interleaved/no_orth" \
  --receipt "$W28/replay_pilot_v26c_no_orth.json" --v26 --v26-no-orth-bypass 2>&1 | tail -1 \
  || echo "replay v26c_no_orth failed (non-fatal)"
"$BIN" --mode replay --arm tidepool --threads 4 --seed $SEED --data "$DATA" \
  --checkpoint wall --precision fp32 --out "$W28/v25_control/ckpt" \
  --receipt "$W28/replay_pilot_v25_ref.json" --v25 2>&1 | tail -1 \
  || echo "replay v25_ref failed (non-fatal)"
mark "phase_b_g5_end"

sha256sum "$BIN" | tee "$W28/binary_sha256_after.txt"
sha256sum "$FROZEN" | tee "$W28/frozen_sha256_after.txt"
mark "end"

echo "RUN_V26C_ALL DONE"