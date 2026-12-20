You are finishing Track 4 of the LPI-206 campaign: URGENT unlock of `Moissanite-Labs/siliglimmer` (Muse Glimmer 1.5 — our sole urgent model flagship under LPI-207; 0 Claude, 0 Neon, $0.00 cloud spend).
The previous worker already cloned `scratch/lpi206_ml_campaign/siliglimmer_repo/`, wrote `scratch/lpi206_ml_campaign/bench_t4_siliglimmer_dyadic_pcwsc.py` (24 KB) and `run_3mode.sh`, and hit the 480s deadline while running the 3x R4 benchmark (`receipt_T4_I-B.json` was 0 B).

Your exact mission (work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition`):
1. Immediately check why `bench_t4_siliglimmer_dyadic_pcwsc.py` / `run_3mode.sh` stalled or was slow (check `t4_siliglimmer_mistral5.log` tail and the benchmark loop sizes), fix any slow loop or bare `assert`s while preserving full scientific fidelity and matched controls, and run all 3 R4 modes cleanly (`-I -B`, `-I -O -B`, `-I -B -W error` using `$HOME/.venvs/aletheia-gpu/bin/python3`) verifying 100% deterministic metric parity across all 3 runs (`seconds` stripped) in <90s total.
2. Complete the forensic diagnosis of `scratch/lpi206_ml_campaign/siliglimmer_repo/` covering ALL four blockers:
   - (a) Continuous BF16 gauge drift (`0.125-0.25` vs `68.09%` off-grid failure) vs exact `0`-error dyadic (`2^j`) gauge + `PC-WSC` (`H_a = H + a*h_bar*I`) + Schur-block quantization targeting `4.0-4.5 bpw` (beating the `6.51 bpw` baseline).
   - (b) DFlash `1.4503x` vs `1.8x` target bottleneck (exact root cause in code/kernels/draft-acceptance/KV/quant coupling and concrete fix).
   - (c) `6.51 bpw` floor/ceil slack & exact bit-budget allocation per layer/projection (protecting high-sensitivity projections like controllers/gates/vision/norms while pushing bulk weights to `4.0-4.5 bpw`).
   - (d) Empty vision smoke test fix (concrete 12-case OCR / VLM evaluation harness).
3. Produce a concrete, PR-ready patch blueprint for `Moissanite-Labs/siliglimmer` (exact file paths, functions, diff summary, tests) AND an exact dollar-capped (`<= $8.00`) HF Jobs H200 launch recipe + `SOP-13` publish checklist for `ahrazzle/SiliGlimmer-1.5-...` (fitting cleanly inside our verified HF remaining budget).
4. Write:
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_T4_SILIGLIMMER_UNLOCK.md` (full forensic report, 3x R4 benchmark table with exact numbers + SHA-256, PR blueprint, and <=$8.00 HF H200 execution plan).
   - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/RECEIPT_T4.md` (STRICTLY <=25 lines executive summary with exact benchmark numbers, R4 verdict, PR files, HF H200 cost/time estimate, and file SHAs).
