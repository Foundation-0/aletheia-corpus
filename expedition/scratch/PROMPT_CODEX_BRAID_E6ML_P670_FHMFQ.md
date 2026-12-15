You are executing a `SOP-22b` cross-portal exact-operator braid (`U-E6-ML × P670 FH-MFQ`) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/braid_e6ml_p670_fhmfq/` (`K-12` orthogonal ML/Quantization, `H4`-clean non-Claude, CPU-only, ZERO checkpoint loads!).

CRITICAL HOST GUARD (`K-06`):
- NEVER load any multi-GB LLM checkpoint (`CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`).
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`).

CONTEXT FILES TO READ FIRST:
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_ml_tropical_margin/FINDINGS.md` & `verify_e6_ml_tropical_margin.py` (our Stage-2 `U-E6-ML` result: `0/133,036` flips for $\rho > 1$; super-additive `FWHT+PC-WSC` on `INT4` [`ε .5015->.1189`, flips `1,455->426`, `2,765/5,763` tube exits], whereas raw block-16 `FWHT` HURT `FP4` [`109` exits vs `352` entries] and global kurtosis alone failed on `3840`-wide sparse-spike activations!)
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/pulse10_interpose/2612.20546.json` (and `P670` entry in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/cartography/frontier_portals.md` — `FH-MFQ`: channel-wise `INT4`/`FP4` selection via Fisher-weighted input Hessian).

BRAID HYPOTHESIS (`SOP-22b` — FAILURE-MODE CANCELLATION BETWEEN `U-E6-ML` AND `P670` `FH-MFQ`):
- `U-E6-ML` proved `INT4 + FWHT` crushes uniform/flattenable heavy-tail channels while `FP4` (E2M1) beats `FWHT + FP4` on non-flattenable sparse outlier channels.
- `P670` (`FH-MFQ`) routes channels between `INT4` and `FP4` via Fisher-weighted input Hessian sensitivity — WITHOUT using tropical margin / block-crest flattenability!
- **TEST:** Build a mixed-regime channel matrix (explicitly combining BOTH: (i) FWHT-flattenable heavy-tail channels AND (ii) sparse non-flattenable Gemma-like spike channels where block-16 crest resists Walsh flattening, across `24` held-out seeds, fixed `4.00 bpw` budget across EVERY arm!) and compare 7 arms head-to-head:
  1. `RTN-INT4` (baseline)
  2. `RTN-FP4` (baseline)
  3. `FWHT+PC-WSC INT4` (pure uniform best-of-`U-E6-ML` INT4)
  4. `PC-WSC FP4` (pure uniform best-of-`U-E6-ML` FP4)
  5. `FH-MFQ-Fisher` (channel-wise INT4 vs FP4 routed by Fisher-weighted Hessian error proxy only, NO FWHT transform)
  6. **`BRAID-TropicalCrest-Hybrid` (`A × B`):** per-channel / per-block exact error-oracle router selecting `{FWHT + PC-WSC + INT4}` on channels where Walsh flattening lowers the quantized worst-case sensitivity $\varepsilon_{\mathrm{ch}}$ (low post-Walsh block crest) AND `{PC-WSC + FP4}` (NO Walsh!) on sparse un-flattenable outlier channels where E2M1 beats Walsh-INT4 — directly minimizing the tropical-margin perturbation $\varepsilon_{\mathrm{eff}}$ at the SAME `4.00 bpw`!
  7. **Quotient-Safe Matched Null Controls (`SOP-25` + Destructive-Interference Test):**
     - `NULL-RandomRouter` (same INT4/FP4 split ratio, random channel assignment across `20` permutations);
     - `NULL-InvertedRouter` (deliberately routes the *wrong* way: Walsh-INT4 on sparse spikes, FP4 on flattenable channels — testing whether destructive interference hurts worse than uniform baselines!);
     - **Falsifier Regime (Pure Isotropic Gaussian):** Verify honestly whether the hybrid braid collapses to pure `INT4` (zero gratuitous gain when outliers are absent!).

METRICS (PREREGISTERED BEFORE RUN):
- Mean $\varepsilon_{\mathrm{eff}}$, tropical tube exits ($\rho > 1$), argmax token flips, KL drift, strict violation count for $\rho > 1$ (must be `0`), win rate across `24` held-out seeds (robustness gate `>= 20/24` seeds against EVERY pure baseline AND against `FH-MFQ-Fisher` AND against `NULL-RandomRouter`!).
- Explicitly check for **destructive interference** (`SOP-22b`): report honestly if `BRAID` fails to beat `FWHT+PC-WSC INT4` or `PC-WSC FP4` or `FH-MFQ-Fisher` on any regime!

DELIVERABLES in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/braid_e6ml_p670_fhmfq/`:
1. `verify_braid_e6ml_p670.py` (deterministic seeded, 0 bare `assert`s, <= 30s), writing `BRAID_E6ML_P670_CERT.json`.
2. Run `3× -I` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `-I -O -B`, `-I -B -W error`) confirming identical `BRAID_E6ML_P670_CERT.json` SHA-256 and `all_checks_passed: true`.
3. Write compact `FINDINGS.md` (`<=30` lines): exact `7`-arm comparison table, `24`-seed win counts, destructive-interference & Gaussian-falsifier verdicts, and SHA-256s.
4. Run `"$HOME/.local/bin/aletheia" audit-check --safety-scan` on all 3 output files (`PASS` on all 3).
5. Write a `<=10`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/braid_e6ml_p670_receipt.txt`.
