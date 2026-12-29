# GPU Strike 21: Deconfounded `M2+R`, `GS-from-S1`, `M2_damp`/`M3`, and `local`-Mode Joint `(s, c)` 16-Centroid LUT Deconvolution on `LiquidAI/LFM3-1.7B`

## Mission
Execute the exact 4-arm mechanistic follow-up engineered from our `SOP27_WHY_PEEL_GPU_STRIKE20.md` causal analysis on `LiquidAI/LFM3-1.7B` (pinned revision `f72dfe953f534820b0cbbbff63b003fd2d43ced5`), keeping ALL baseline splits, controls, and strict pre-test freeze identical to Strike 20!

Read FIRST (do NOT guess any path, hyperparameter, or scale format):
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/SOP27_WHY_PEEL_GPU_STRIKE20.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/ASTRA_GPU_STRIKE20_REPORT.md`
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/deliverable/` (`PROTOCOL.md`, `factorial.py`, `choose.py`, `common.py`, `sequential.py`, `candidate.py`, `evaluate.py`, `inputs.py`)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike19_fisher_lut_deconv/deliverable/march.py` (to see exact `mode="local"` vs `mode="teacher"` and the Strike 19 `centroid=True` teacher-target bug!)

## Working Directory & Outputs
- Work inside: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike21_lfm3_breakthrough/`
- Standalone clean deliverable directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike21_lfm3_breakthrough/deliverable/` (ZERO weights, ZERO `__pycache__`, ZERO host paths, ZERO internal IDs!)
- Final report: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike21_lfm3_breakthrough/ASTRA_GPU_STRIKE21_REPORT.md`
- If ANY zero-byte / zero-FLOP arm STRICTLY beats `M2` (`0.093935 / 0.082184 / 0.061389 / 0.063132` KL) on frozen selection AND passes all promotion gates (including curing or beating `M2` on reference PPL!), stage a clean HF candidate in `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v3/` (do NOT touch `...-v2/` or upload anything!). If `M2+R` beats `M2` on PPL with `>= 99.3%` KL retention OR beats `M2` on both KL and PPL, stage it cleanly as `v3` candidate (or report exact verdict `PROMOTE_V3` vs `KEEP_M2_V2`).

## Mandatory GPU, Host, and Statistical Discipline
- Python interpreter: `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (`PYTHONDONTWRITEBYTECODE=1 HF_HUB_OFFLINE=1 PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`).
- Wrap EVERY GPU stage via:
  `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 10 --require-gpu-idle --wait-seconds 900 --timeout-seconds 600 -- <cmd>`
- After EVERY GPU stage: confirm `torch.cuda.memory_allocated() == 0` and `nvidia-smi` free (`< 50 MiB`).
- Reuse the EXACT pinned 64-window calibration/hyper/selection split (`48` fit, `8` hyper-validation, `8` frozen selection) and the EXACT 4 held-out test splits (`Wiki 2K`, `Wiki 16K`, `GSM8K`, `ARC-C`) from Strike 20, with zero token 8-gram or 64-character overlap and a cryptographic `freeze.sha256` written BEFORE touching any test split!
- Include matched **reflected nulls** (`N_<arm>`, reflecting fitted scale/centroid deltas across the baseline) for EVERY promoted / headline arm (null MUST win `0` windows!).

## Four Core Hypotheses / Arms to Test Cleanly

### Arm 1 — `M2+R` (Zero-Byte, Zero-FLOP `embedding_norm.weight` Refit on Top of `M2`)
- **Hypothesis:** In Strike 20, `M2` crushed `v1` on KL (`+4.17 pp` to `+6.03 pp`) but nudged reference PPL up slightly (`+0.01` to `+0.24`) solely because `v1` applied `factorial.readout(..., hinge=True)` (`kl + 0.05 * nll`) on `embedding_norm.weight`, while `M2` kept raw `A` `embedding_norm.weight`.
- **Implementation:** Take exact `M2` scales, run `factorial.readout(..., hinge=True)` on `embedding_norm.weight` (using ONLY the 48 fit / 8 hyper / 8 selection windows; zero test leakage!), check BOTH `kl`-only and `kl + 0.05 * nll` selection on rows `56..63`.
- **Kill Gate:** Cures the PPL gap vs `v1` on `>= 3/4` splits while retaining `>= 99.0%` of `M2`'s KL reduction (or beating `M2` on KL too!). `0 B` delta, `0` FLOPs.

### Arm 2 — Deconfounded `GS-from-S1` (Settling Jacobi vs Gauss-Seidel with ZERO Confounders!)
- **Hypothesis:** Strike 20's `GS1` was confounded (started from `A` with uniform `λ = 0.05` instead of starting from `S1` with the exact 12-point `(λ_α, λ_η)` ridge grid that `M2` used!).
- **Implementation:** Start from EXACT pinned `S1` scales. Run sequential layer-by-layer Gauss-Seidel (`GS_S1`, updating upstream layers immediately as you march layer 0 → 23) using the **EXACT SAME 12-point `(λ_α, λ_η)` ridge grid** as `M2`! Test damping `γ ∈ {1.0, 0.90}` on hyper-validation (`8` windows) so the ONLY difference vs `M2` (at `γ = 1.0`) is Jacobi vs Gauss-Seidel update order!
- **Kill Gate:** Report the exact causal delta `KL(GS_S1) - KL(M2)` on hyper-val, selection, and all 4 test splits + reflection ratio `R` + per-layer drift. Either `GS_S1` beats `M2` (proving Gauss-Seidel really wins once deconfounded!) OR `M2` STILL beats `GS_S1` (proving simultaneous Jacobi genuinely outperforms sequential Gauss-Seidel on nonlinear LFM3 layers — a true bedrock theorem!).

### Arm 3 — Damped `M2` (`M2_damp`, `γ ∈ {0.80, 0.90}`) + 3rd-Pass `M3_damp` (Fixed-Point Stability Test)
- **Hypothesis:** `M3` (3rd Jacobi pass from `M2`) had slight hyper-val regression (`0.07903 > 0.07873`) due to step-2/3 overshoot (`η_naive ≈ 1.06–1.12 > 1.0`). Damping the pass-2 / pass-3 scale update `d ← γ d` (`γ ∈ {0.80, 0.90}` chosen on hyper-val) may bring `η_naive → 1.00`, drop `R → 3.0`, and lower test KL further!
- **Kill Gate:** Compare `M2_damp` and `M3_damp` vs `M2` on hyper-val, selection, and all 4 test splits (`0 B` delta, `0` FLOPs).

### Arm 4 — True `local`-Mode Joint `(s, c)` 16-Centroid LUT Refit (Breaking the `4.4%` Scale-Ray Ceiling!)
- **Hypothesis (Strike 19 T1 Catch!):** `95.6%` of LUT4 quantization SSE sits OUTSIDE the 1D scale ray in the 16-entry LUT codebook `c` itself. Strike 19's `C1` failed ONLY because `march(..., centroid=True)` used `mode="teacher"`, injecting the error-inversion bias $-\mathrm{Cov}(W_t \Delta X, X_s) G_{X_s}^{-1}$!
- **Implementation:** Starting from the best scale arm (`M2` or `GS_S1` chosen on hyper-val!), optimize the 16-entry LUT centroids `c` using strictly **LOCAL student-covariance target** $y_{i,t} = W_{t,i,:} x_t^S$ (zero teacher-target leakage!):
  1. **`LUT_global` (0 B storage delta, 0 extra FLOPs!):** Solve the ridge-regularized $16 \times 16$ linear system across all 153 LUT4 projections for a single improved shared 16-entry codebook `c_new` (tuning `λ_c` on the 8 hyper-val windows, keeping `c_new` monotonic/antisymmetric if the baseline LUT is symmetric, or unconstrained 16-float), followed by 1 alternating scale refit `s` under the updated `c_new`!
  2. **`LUT_per_proj` (Diagnostic ablation — `+4.9 KiB` / `0.00037%` storage, `0` extra FLOPs!):** Also test per-projection 16-entry codebook `c_p` (ridge-shrunk toward `c_0` with `λ_c` tuned on hyper-val) + 1 alternating scale refit `s`, to measure the exact ceiling of per-layer vs global centroid deconvolution!
  - Include exact reflected null `N_LUT` (reflecting centroid+scale deltas across the baseline) to confirm `0` null wins!
  - Note clearly if `LUT_global` requires storing a 32-byte `lut` tensor or updating the constant table in `lut4.py` (exact byte accounting — never fake `0 B`!).

## Frozen Selection, Verification & Packaging
- Freeze the winning arm (`BEST_21`) strictly on selection windows `56..63` and write `deliverable/results/freeze.sha256` BEFORE running ANY test split (`Wiki 2K`, `Wiki 16K`, `GSM8K`, `ARC-C`).
- Run complete test evaluation across ALL arms (`A`, `v1`, `M2`, `M2+R`, `GS_S1`, `M2_damp`, `M3_damp`, `LUT_global`, `LUT_per_proj`, plus reflected nulls!), logging exact Forward KL, Reference PPL, `56`-window win counts vs `A`, `v1`, and `M2`, greedy 16-token teacher agreement (`GSM`, `ARC`), reflection ratio `R`, and per-layer drift.
- If `BEST_21` beats `M2` on frozen selection AND passes every promotion gate (beats `M2` on test splits, `0` null wins, `0` extra FLOPs):
  - Stage `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v3/` with exact storage diff, cold GPU reload verification, 3-pair paired decode benchmark (`tok/s`, real NVML `W`, `J/tok`, `tok/J`, `Wh/run`, peak VRAM MiB), R4 3-mode `test_cpu.py`, `apros --dupes --strict 0/0` README, `LICENSE`/`NOTICE`, and `SHA256SUMS`.
- Regardless of promotion (`PROMOTE_V3` vs `KEEP_M2_V2` vs `DIAGNOSTIC_BREAKTHROUGH`):
  - Package clean standalone `deliverable/` (`README.md` passing `verify_apros_gate.py --dupes --strict` `0/0`, `PROTOCOL.md`, code, `results/*.json`, `SHA256SUMS` 100% OK, R4 3-mode CPU checks PASS, `0` host paths, `0` internal IDs, `0` weights, `0` `__pycache__`).
  - Write crisp `ASTRA_GPU_STRIKE21_REPORT.md` (`<= 110` lines) starting with `# VERDICT: PROMOTE_V3` or `# VERDICT: KEEP_M2_V2` (or `# VERDICT: PROMOTE_PER_PROJ_LUT` if per-proj LUT breaks open a massive new gain!), with full quantitative tables for ALL 4 arms, exact causal verdict on Jacobi vs deconfounded GS, PPL-fix verdict on `M2+R`, centroid-ceiling verdict on `LUT_global` / `LUT_per_proj`, and exact `SHA256SUMS` digests.
