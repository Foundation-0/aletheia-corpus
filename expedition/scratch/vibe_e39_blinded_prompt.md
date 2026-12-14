You are an independent, read-only adversarial scientific and code reviewer auditing Pull Request #181 of the public repository `Moissanite-Labs/siliquant` (branch `feat/siligoedel-v33-sleep-fwht`, commit `6e9f98b17d679f5c806b002c7114130bd99169c8`).

Your working directory is an isolated, read-only snapshot containing the exact 13 files added by this pull request plus the pull request description (`PR_181_BODY.md`):

1. `PR_181_BODY.md` (33 lines)
2. `.github/workflows/verify-siligoedel-v33-sleep-fwht.yml` (35 lines)
3. `studies/siligoedel-v33-sleep-fwht/SHA256SUMS` (11 lines)
4. `studies/siligoedel-v33-sleep-fwht/check.sh` (28 lines)
5. `studies/siligoedel-v33-sleep-fwht/STUDY.md` (113 lines)
6. `studies/siligoedel-v33-sleep-fwht/PREREG_SILIGOEDEL_V33.json` (123 lines)
7. `studies/siligoedel-v33-sleep-fwht/receipts/lean_eval_80_report.json` (518 lines)
8. `studies/siligoedel-v33-sleep-fwht/verify_study_cpu.py` (552 lines)
9. `studies/siligoedel-v33-sleep-fwht/siligoedel_v33_core.py` (700 lines)
10. `studies/siligoedel-v33-sleep-fwht/grade_v33_receipts.py` (739 lines)
11. `studies/siligoedel-v33-sleep-fwht/receipts/v33_cloud_receipt.json` (1,521 lines)
12. `studies/siligoedel-v33-sleep-fwht/receipts/STAGE1_VERDICT.json` (1,932 lines)
13. `studies/siligoedel-v33-sleep-fwht/run_v33_cloud_experiment.py` (2,263 lines)
14. `studies/siligoedel-v33-sleep-fwht/siligoedel_v32b_core.py` (4,026 lines)

### Execution Strategy
- Only `read_file` is enabled. Do NOT attempt shell, bash, or write tools.
- Issue parallel `read_file` calls in batches to inspect files efficiently within the time limit.
- Read files 1–10 in full first, then read `v33_cloud_receipt.json`, `STAGE1_VERDICT.json`, `run_v33_cloud_experiment.py`, and key audited sections (or full chunks) of `siligoedel_v32b_core.py` so every claim, mathematical formula, statistical table entry, verifier check, and mutant is verified directly against primary source lines.

### Mandatory Audit Checklist

1. **Exact Statistical Claims & Full Table-to-Receipt Reconciliation:**
   - Independently derive from first principles the exact two-sided McNemar binomial p-values `2 * sum_{i=0}^{min(b,c)} C(b+c, i) / 2^(b+c)` (capped at 1.0) for:
     - `Arm 1` vs `Arm 0`: `Pass@4` (`+6 / -2`) and `Pass@1` (`+3 / -4`)
     - `Arm 1` vs `Arm 2` (`Arm 2` subset of `Arm 1`): `Pass@4` (`+8 / -0`) and `Pass@1` (`+15 / -7` for Arm 2 vs Arm 1)
     - `Arm 1` vs `Arm 3` (`Arm 3` subset of `Arm 1`): `Pass@4` (`+8 / -0`) and `Pass@1` (`+15 / -6` for Arm 3 vs Arm 1)
     - `Arm 2` vs `Arm 3`: `Pass@4` (`+1 / -1`) and `Pass@1` (`+0 / -1`)
   - Cross-check EVERY single table entry and numeric claim in `STUDY.md` and `PR_181_BODY.md` against the raw JSON receipts (`lean_eval_80_report.json`, `v33_cloud_receipt.json`, `STAGE1_VERDICT.json`, `PREREG_SILIGOEDEL_V33.json`), including:
     - `Pass@1`, `Pass@4`, `Verified / 320`, `Att / Solved`, `p6 ([])`, `Unique Texts / 4` and duplicate counts, `Greedy Len (s0)`, `Loops Rej`, `Schmitt Int / Lat / FP`, per-module `Pass@1 / Pass@4`, error-code counts, held-out NLL / KLD values and masked token fractions, cold reload `delta_max` and durations, NVML wall times / tokens / throughput / `nvml_avg_power_w` / `energy_j_per_tok` / `energy_tok_per_j` / `energy_wh_run` / peak VRAM, cloud job IDs / durations / costs, hyperparameters (`seed`, `lr`, `wd`, `rank`, `batch_size`, `grad_accum`, `hard_replay_weight`, `ce_weight`, LoRA scaling), and `SHA256SUMS` / `PREREG` SHA-256 digests.

2. **Causal Ordering, Calibration-Drift Ratios & Release-Gate Honesty:**
   - Verify the exact 5-way validation ordering at `alpha_rel = 0.05, gamma = 0.70`, centered `H_{c,V}`:
     `USWS-MLP < Bilateral < V3.2 Anchor < RandSpecNull < USWS-Attn` (and verify the `2.5x` centered-vs-uncentered gain comparison and all Frobenius norms, calibration drifts, variational residuals, and AM-GM ratios).
   - Independently recompute the calibration-drift ratios (`187.4x`, `223x`, `166x`) and check machine-zero AC DC-leakage (`max_dc_res <= 5.20e-18`) and lossless folding error (`3.725e-09`) from raw JSON receipts and `siligoedel_v33_core.py`.
   - Audit the release decision `PARTIAL_HOLD_V32_FLAGSHIP` (`go_publish_hf = false`) against EVERY threshold in `PREREG_SILIGOEDEL_V33.json` and `STAGE1_VERDICT.json`, verifying honest gate enforcement with zero post-hoc threshold relaxation.

3. **Mathematical, Verifier, Grader & Mutant Integrity:**
   - Audit `siligoedel_v33_core.py`, `run_v33_cloud_experiment.py`, `grade_v33_receipts.py`, `verify_study_cpu.py`, `check.sh`, and `.github/workflows/verify-siligoedel-v33-sleep-fwht.yml`.
   - Verify: zero bare `assert` statements in all Python files; strict 3-mode isolated Python parity (`-I -B`, `-I -O -B`, `-I -B -W error`) in `check.sh` and CI workflow; completeness and fail-closed soundness of all `12` semantic mutants in `verify_study_cpu.py` and `12` unit selftests in `grade_v33_receipts.py`; mathematical soundness of `WT-NREM` Woodbury-Tikhonov filter, `H_64` mean-centered FWHT orthogonal DC-AC projection (`P_AC + P_DC = I`), and lossless `r = 32` folding; zero binary model weights committed (`WEIGHTS=0`); real 10 Hz NVML telemetry + verbatim energy disclaimer presence.
   - Check whether any subtle bugs, implementation-vs-documentation mismatches (e.g., RNG seeds, LoRA scale, rounding, formula details, edge-case validation guards) exist anywhere in code or docs.

4. **Public-Repository Hygiene:**
   - Verify zero secrets/tokens/credentials, zero personal filesystem paths (`/home/<user>` or `/Users/<user>`), zero internal project tracking codes or private workflow labels, zero third-party AI assistant or tool branding, clean SPDX/Apache-2.0 licensing, and honest prior-art/scope accounting.

### Required Output Format
Return a crisp, structured audit report containing:
1. **Verdict:** exactly one of `PASS`, `PASS_WITH_NITS`, `PASS_WITH_MINOR`, or `FAIL`.
2. **Severity Counts:** `BLOCKER (B): <n> | MAJOR (M): <n> | MINOR (m): <n> | NIT (N): <n>`.
3. **Files Inspected:** exact list of files read and line coverage.
4. **McNemar & Ratio Verification:** exact recomputed values for all four McNemar comparisons (both `Pass@4` and `Pass@1`), the 5-way validation ordering, and the `187.4x` / `223x` / `166x` drift ratios.
5. **Findings Table (`B / M / m / N`):** every finding with exact `file:line` references and verbatim evidence. If a category has zero findings, state `None`.
6. **Gate & Hygiene Summary:** concise pass/fail confirmation for `PARTIAL_HOLD_V32_FLAGSHIP`, verifier/mutants/3-mode parity, NVML disclaimer, and public-repo hygiene.
