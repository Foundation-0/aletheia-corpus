# SOP-25 x SOP-27 Recursive Why-Peel & T1–T4 False-Bedrock Sieve: `GPU_STRIKE19` (`W3_FALSIFIED` & `M2` Local Student-Covariance Breakthrough)

An explicit expectation-mismatch / surprise fired in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike19_fisher_lut_deconv/ASTRA_GPU_STRIKE19_REPORT.md`:
1. **`W3` (Diagonal Fisher weighting $\beta > 0$) was FALSIFIED:** validation selected $\beta = 0$; positive $\beta = 0.25$ (`F_pos`) only nudged the reflection ratio $R$ from `5.25 -> 4.92` (`5.77 -> 5.46` on ARC-C) and slightly *increased* KL on GSM8K (`+0.000013` nats).
2. **Simultaneously, `M2` (2-pass LOCAL student-covariance propagation: fitting layer $\ell$ against `W_teacher @ X_student_prev` rather than `W_teacher @ X_teacher`) SMASHED `v1` (`S+R`) across ALL 4 splits at `0` extra bytes and `0` extra inference FLOPs:**
   - Wiki 2K: `-27.39%` (`+5.61 pp` over `v1`), Wiki 16K: `-27.20%` (`+4.17 pp`), GSM8K OOD: `-20.18%` (`+4.48 pp`), ARC-C OOD: `-21.76%` (`+6.03 pp`), `56/56` window wins, `0/24` null wins, `101.28%` decode retention!
   - Crucially, `M2` **crashed the reflection ratio $R$ from `5.25 / 4.75 / 5.38 / 5.77` down to `3.30 / 3.26 / 3.42 / 3.52`**, AND `M2_local` (`0.07873` hyper-val) beat `M2_teacher` (`0.08233`, worse than `S1 = 0.08192`!), AND `S_damp` (`γ = 0.80`) beat `S+R` on ALL 4 splits, AND `C1_global`/`C1_perproj` 16-centroid LUT refits did NOT beat `S1`!

## Source Files to Inspect (Read-Only, Zero GPU, Zero Edits to `deliverable/`)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike19_fisher_lut_deconv/ASTRA_GPU_STRIKE19_REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike19_fisher_lut_deconv/deliverable/PROTOCOL.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike19_fisher_lut_deconv/deliverable/DIAGNOSTIC.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike19_fisher_lut_deconv/deliverable/results/{audit,evaluation,fisher,multi,centroids,start,sensitivities,selection}.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike18_lfm3_deconv/SOP27_WHY_PEEL_LFM3_3ARCH.md`

Also run `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/tools/portal_ingest_interpose.py --title "Student-covariance local operator projection vs teacher-target error inversion in multi-layer quantized networks" --text "<Stage-A label-stripped bare operator summary>" --json` to surface exact-operator convergences across our 7 pillars.

## Mandatory SOP-25 x SOP-27 Peel + T1–T4 False-Bedrock Sieve
1. **Isolate the Hidden Assumption in 1 Equation (`SOP-25`):**
   Write out the exact multi-layer residual-stream decomposition separating:
   - Single-layer Fisher metric misalignment (`W3`: diagonal token/row weighting of $G_X$) vs
   - **Cross-layer activation covariance shift** ($G_{X^{\text{student}}} \ne G_{X^{\text{teacher}}}$) AND **cross-layer bilinear Hessian coupling** $2 \sum_{\ell < m} \Delta s_\ell^\top H_{\ell m} \Delta s_m$ vs
   - **Local operator projection (`W_teacher @ X_student`) vs Error-inversion (`W_teacher @ X_teacher`)**: prove algebraically why minimizing $\|W_s X_s - W_t X_t\|_F^2 = \|(W_s - W_t) X_s - W_t \Delta X\|_F^2$ introduces a non-generalizing bias term $-\mathrm{Cov}(W_t \Delta X, X_s) G_{X_s}^{-1}$ that overfits calibration upstream perturbations $\Delta X$, whereas minimizing $\|(W_s - W_t) X_s\|_F^2$ is an **unbiased oblique projection** of the exact operator $W_t$ onto the student's actual runtime support!
2. **Apply the Mandatory 4-Test False-Bedrock Sieve (`T1`–`T4`) to ALL 4 Surprises:**
   - **Surprise 1 (`W3` Fisher weighting failed):**
     - `T1` (Prototype/bug/approximation split): Did `F_pos` fail because diagonal token/row sensitivity (`1.275%` grad error) misses *off-diagonal* logit-Jacobian cross-channel coupling $J_\ell^\top H_{\mathrm{KL}} J_\ell$, OR because the dominant excess in $R$ (`5.25 -> 3.30`) was NEVER single-layer metric mismatch at all? Quantify the exact share of $(R - 3)$ explained by `M2` (`(5.25-3.30)/(5.25-3.0) = 86.7%` on Wiki 2K, `85.3%` on Wiki 16K, `82.2%` on GSM8K, `81.1%` on ARC-C!) vs `F_pos`!
     - `T2` (Basis/metric/representation swap): Could a *block-diagonal / low-rank Kronecker* output Fisher or exact Gauss-Newton residual pullback still capture the remaining `R - 3 ≈ 0.26..0.52` after `M2`?
     - `T3` (Dual/quotient/inversion flip): Compare **Jacobi 2-pass (`M2`)** vs **Sequential Layer-by-Layer Gauss-Seidel (`GS1`/`GS2`)** — in Jacobi, layer $\ell$ sees activations from Pass-1 scales $s_{<\ell}^{(1)}$, whereas in Gauss-Seidel layer $\ell$ sees activations from FINAL committed scales $s_{<\ell}^{\text{final}}$! Does Gauss-Seidel eliminate the remaining overshoot (`R ≈ 3.26..3.52 -> ≤ 3.0`)?
     - `T4` (True-bedrock certificate vs `FALSE_BEDROCK_SUSPECT`): Explicitly certify which pieces hit mathematical bedrock and tag any unresolved piece `FALSE_BEDROCK_SUSPECT` with its falsifiable next test!
   - **Surprise 2 (`M2_local` crushed `M2_teacher` by `0.0787` vs `0.0823`):** Peel through T1–T4.
   - **Surprise 3 (`M3` beat `M2` on ALL 4 test splits `0.09391/0.08209/0.06086/0.06285` + GSM8K exact match `1/8`, yet lost hyper-validation `0.07364` vs `0.07342`):** Peel why `M3` improved OOD test while slightly regressing 8-window selection (`T1` sample variance vs `T3` fixed-point oscillation / Jacobi step-size $\gamma < 1$ damping!).
   - **Surprise 4 (`C1_global`/`C1_perproj` 16-centroid LUT refit failed to beat `S1`):** Peel why! Was it because `C1` kept the packed integer indices `q ∈ {0..15}` FROZEN (a zero-index-update centroid refit on Gaussian-optimal centroids has almost zero slack once per-group FP16 scales already absorb radial scaling), OR because `C1` was fitted on `X_teacher` instead of `X_student`?
3. **SOP-22 Neighbor Excavation (`U-1..U-5`) & Cross-Architecture Transfer Predictions:**
   - Exact quantitative predictions for transferring `Gauss-Seidel Local Student-Covariance Scale Deconvolution` (`GS1`/`GS2` + optional per-layer damping $\gamma_\ell$) to **`LFM3-1.7B`** (`GPU_STRIKE20`), **`Gemma-4-E4B-IT`**, and **`Dory-2.0-4B`** (explicitly accounting for tied-head RMSNorm vs PLE/KV-sharing vs Mamba/SSM recurrent state propagation!).
   - Exact-operator hits from `portal_ingest_interpose.py` (rejecting vocabulary smuggling under Law 5).

## Output
Write your rigorous, equation-backed report (`<= 140 lines`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike19_fisher_lut_deconv/SOP27_WHY_PEEL_GPU_STRIKE19.md`
