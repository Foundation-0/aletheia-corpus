# W17-A2: Finish Peel 9 (`Value 27` Brake Autopsy) `3× R4` Parity & Emit Report + Receipt

`W17-A` (`probe_w17a_value27_brake_peel9.py`) ALREADY completed:
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/scripts/probe_w17a_value27_brake_peel9.py`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w17a_results.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w17a_work/r4_norm.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/w17a_work/write_report.py`

It timed out (`rc=124`) ONLY during the second R4 pass (`-I -O -B`).

## Your Exact, Bounded Finish-Up Mission (DO NOT rewrite or re-run exploratory experiments!)
1. Inspect `scripts/probe_w17a_value27_brake_peel9.py` and `w17a_work/r4_norm.log` to verify exact CLI flags and confirm **0 bare `assert`s** in `probe_w17a_value27_brake_peel9.py` (`ast` check).
2. Confirm `w17a_results.json` and `w17a_work/r4_norm.json` have identical SHA-256 (if `r4_norm.json` was the `-I -B` pass).
3. Run the remaining TWO R4 parity passes cleanly (sequentially, CPU-only `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`, wrapped via `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --timeout-seconds 360 -- ...`, NO `--require-gpu-idle`):
   - Pass 2 (`-I -O -B`) $\to$ `w17a_work/r4_opt.json`
   - Pass 3 (`-I -B -W error`) $\to$ `w17a_work/r4_warn.json`
4. Verify ALL THREE (`r4_norm.json`, `r4_opt.json`, `r4_warn.json`) are **byte-identical** (`sha256sum`), and match `w17a_results.json`.
5. Inspect `w17a_work/write_report.py` (and `PROMPT_W17A_VALUE27_BRAKE_PEEL9.md` if needed to ensure all required sections, T1–T4 table, E1/E2/E3/E4 exact numbers, and `<=20L` receipt are generated cleanly) and run it (or update it only if needed to inject the verified 3-mode R4 SHA-256) to emit:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W17A_VALUE27_BRAKE_PEEL9.md`
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_W17A_PEEL9.md` (**strictly `<=20` lines**, with exact `E1`/`E2`/`E3`/`E4` counts, `3× R4` SHA-256, `0` bare asserts, and `T4` verdicts).
6. Ensure zero background processes remain alive before exiting.
