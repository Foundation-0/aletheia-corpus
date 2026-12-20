You are verifying and summarizing Track 2 (`codex/gpt-6.3-astra`) outputs in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/`.
1. Inspect `scratch/lpi206_ml_campaign/scripts/verify_t2_operators.py` (verify 0 bare `assert`s via AST check) and run it across all 3 R4 modes using `$HOME/.venvs/aletheia-gpu/bin/python3` (`-I -B`, `-I -O -B`, `-I -B -W error`) confirming 100% deterministic parity (stripping wall-clock timing fields if any).
2. Read `scratch/lpi206_ml_campaign/REPORT_T2_MATH_TO_ML_OPTIMIZERS.md` thoroughly.
3. Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_T2.md` (STRICTLY <=25 lines) containing:
   - R4 parity verdict + SHA-256 of `verify_t2_operators.py` and `REPORT_T2_MATH_TO_ML_OPTIMIZERS.md`.
   - Exact surviving bridges vs killed obstructions ("Which bridges survive?").
   - Exact quantitative benchmark numbers for all 4 operators: (1) Dyadic-SiliQuant v2, (2) HoloLoop-FERN v2, (3) SOP-25 inversion of EXP-ML205-06 (page view + dyadic row gains + residual adapter), (4) REINFORCE-K-Band.
   - Exact Muse Glimmer 1.5 Dyadic-SiliQuant v2 composition & release gates.
   - Any unexpected/falsified result flagged for SOP-27 Why-Peeling.
