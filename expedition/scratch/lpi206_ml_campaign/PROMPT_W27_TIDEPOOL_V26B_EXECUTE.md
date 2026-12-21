# Tidepool v2.6b W27 Execution Finisher (100% Pure CPU, Zero GPU)

## Context
The prior `Tidepool v2.6b` worker already rebuilt `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool` (`--self-test-v2` 276/276 PASS) and authored:
- `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26b_pilot/run_v26b_all.sh`
- `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26b_pilot/write_findings_w27.py`
before hitting its 600s wall-clock deadline right as it finished editing `write_findings_w27.py`.

## Constraints
- 100% PURE CPU ONLY (NEVER invoke CUDA/GPU!).
- Wrap heavy training/benchmark execution with `python3 -I -B [REDACTED_SECRET:unix_home_path]/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py --exec --min-mem-gib 10 --timeout-seconds 360 -- ...`.
- ZERO bare `assert`s in any Python script you touch or run.
- ZERO em dashes (U+2014) and ZERO en dashes (U+2013) in all generated Markdown reports/receipts!

## Steps
1. Inspect `[REDACTED_SECRET:unix_home_path]/hf-datasets/lpi239_fable_slice/stage3b_v26b_pilot/run_v26b_all.sh` and `write_findings_w27.py` (plus verify `[REDACTED_SECRET:unix_home_path]/Projects/tidepool/tidepool --self-test-v2` passes cleanly).
2. Fix any trivial bug, missing flag, or em/en dash in `run_v26b_all.sh` or `write_findings_w27.py`.
3. Execute `run_v26b_all.sh` cleanly under `host_resource_guard.py` (sequentially, contention-free, pure CPU) so the matched-update 400-step `LPI-261` ablation (`v2.6b` vs `No-OrthBypass` vs `AR`) and 30s `v2.5_ref` control produce real JSON metrics and checkpoints!
4. Run `write_findings_w27.py` (under `python3 -I -B`) and verify ALL THREE required W27 outputs exist, are non-empty, have real measured numbers (no placeholders), and have `0` em dashes (`U+2014`) and `0` en dashes (`U+2013`):
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W27_LPI239_TIDEPOOL_V26B_HOTLOOP.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W27_TIDEPOOL_V26B.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W27_LPI239_TIDEPOOL_V26B.md` (`<=25` lines, include explicit `GO_TO_220S_STAGE3B` or `HOLD` verdict, exact measured `sites/s`, `BPB`, `Eq. 10 R_ret`, SHA-256s, `em=0 en=0`).
