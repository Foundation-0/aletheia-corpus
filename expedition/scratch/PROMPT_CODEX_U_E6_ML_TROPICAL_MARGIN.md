You are executing `U-E6-ML` (`K-12` orthogonal ML/Quantization bridge, H4-clean non-Claude) in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_ml_tropical_margin/`.

CRITICAL HOST GUARD (`K-06`):
- NEVER load any multi-GB LLM checkpoint or Hugging Face weights (`MemAvailable ~ 2 GiB`, `CUDA_VISIBLE_DEVICES=""`, `HF_HUB_OFFLINE=1`).
- Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1`) for numpy/scipy/torch if needed, or pure exact/high-precision Python.

SCIENTIFIC OBJECTIVE (TESTING `E6-ML` + `Why #6` — TROPICAL MARGIN RATIO & ARCHIMEDEAN LSE COLLAR IN QUANTIZATION):
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/math_to_math_convergence_weave/E6_TROPICAL_CROSSING_PEEL.md` (specifically the `E6-ML` Archimedean LSE vs Tropical Margin section) first.
Then check `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` and `$HOME/Projects/` (e.g. `SiliQuant`, `transverse-interp`, `scratch/`) for any ALREADY-SAVED compact real logit / activation / weight-slice / Hessian files (`< 30 MB`, e.g. `.npz`, `.npy`, `.pt`, `.json`) from our `SiliQuant` / `Qwen3.5-9B` / `Gemma-4-E4B` / `SiliGoedel` runs.
- If real saved logit/activation/weight artifacts exist (`< 30 MB`), evaluate directly on them!
- Otherwise (or in addition, clearly tagged `REAL_SAVED_DATA` vs `EXACT_SYNTHETIC_BENCHMARK` per Law 4 honesty!), construct a rigorous, preregistered benchmark modeling the exact `SiliQuant` pipeline:
  1. **Exact Tropical Margin Criterion (`Sigma_trop`):** For logits $z \in \mathbb{R}^V$ with top-2 margin $\Delta_{\mathrm{margin}} = z_{(1)} - z_{(2)}$ and quantization perturbation $\delta z = \tilde{z} - z$ with effective scale $\varepsilon_{\mathrm{eff}} = \|\delta z\|_\infty$ (and RMS scale $\sigma_{\mathrm{eff}}$), define the tropical margin ratio $\rho = \Delta_{\mathrm{margin}} / (2 \varepsilon_{\mathrm{eff}})$.
     - Prove & empirically verify the **Hard Deterministic Boundary:** $\rho > 1 \implies$ `0.00%` argmax token flips (exact impossibility of crossing $\Sigma_{\mathrm{trop}}$!), while flips concentrate sharply inside the tropical Wilkinson tube $\rho \in [0, 1]$!
  2. **Quantizer & Operator Comparison (Same Seed + Matched Out-of-Sample Seeds):**
     - Compare naive RTN `INT4` / `FP4` (E2M1) / `2-bit` against **Mean-Centered FWHT** (`H_d / sqrt(d)`) and **PC-WSC Tikhonov shift** ($H_a = H + a I, a = 0.15$) on heavy-tailed outlier activations (matching real LLM kurtosis / outlier channels) + ill-conditioned Hessians ($\kappa(H) \in [10^3, 10^6]$).
     - Measure: (a) coordinate peak-to-RMS ratio $\|x\|_\infty / \|x\|_2$, (b) empirical $\varepsilon_{\mathrm{eff}}$ reduction, (c) fraction of tokens ejected out of the tropical tube $\rho \le 1$, (d) empirical argmax token-flip rate, (e) KL / cross-entropy drift, and (f) exact **Archimedean LSE Thermal Collar** $0 < T \log(\sum_j e^{(z_j - z_{(1)})/T}) \le T \log V$ vs ultrametric collar $= 0$ across temperatures $T \in \{0.1, 0.5, 1.0, 2.0\}$!
  3. **Quotient-Safe Matched Null Controls (`SOP-25`):**
     - Include multi-permutation OOD + scrambled-channel nulls (`>= 20` independent seeds) and test whether FWHT/PC-WSC gains survive permutation nulls vs random orthogonal rotations, AND test a **deliberate falsifier** (e.g., dense Gaussian isotropic activations with zero outliers where FWHT gives ~0 peak-to-RMS reduction — proving FWHT's benefit specifically tracks peak-to-RMS kurtosis, not magic!).

DELIVERABLES in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_ml_tropical_margin/`:
1. `verify_e6_ml_tropical_margin.py` (deterministic seeded, 0 bare `assert`s, fast <= 30s), writing `E6_ML_STAGE2_CERT.json`.
2. Run `3× -I` (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` with `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `-I -O -B`, `-I -B -W error`), confirming identical `E6_ML_STAGE2_CERT.json` SHA-256 across all 3 runs and `all_checks_passed: true`.
3. Write compact `FINDINGS.md` (`<=30` lines): exact numbers, data-provenance tag (`REAL_SAVED_DATA` and/or `EXACT_SYNTHETIC_BENCHMARK`), exact tube-violation counts (`0` flips for $\rho > 1$), FWHT + PC-WSC ejection rates, LSE collar bounds, matched-null & falsifier outcomes, and SHA-256s.
4. Run `"$HOME/.local/bin/aletheia" audit-check --safety-scan` on all 3 output files (PASS on all 3).
5. Write a `<=10`-line receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/u_e6_ml_receipt.txt`.
