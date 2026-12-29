# SOP-25 Expectation-Mismatch Inversion & SOP-27 Recursive Why-Peel: GPU Strike 20 (`M2` Jacobi vs `GS1`/`GS2`/`GS_block` on `LFM3-1.7B`)

Perform a rigorous, code-grounded **SOP-25 Expectation-Mismatch Inversion**, **SOP-27 Recursive "Why?" Peel** (with T1–T4 false-bedrock sieve), and **SOP-22 Unlock Horizon (`U-1..U-5`)** analysis of `GPU_STRIKE20` (zero GPU needed; pure code + JSON + exact math inspection).

## Primary Files to Read (Zero Guessing — Inspect Exact Code & Primary JSONs)
1. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/ASTRA_GPU_STRIKE20_REPORT.md`
2. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/deliverable/` (`PROTOCOL.md`, `factorial.py`, `choose.py`, `candidate.py`, `evaluate.py`, `common.py`, and key `results/*.json`, especially `drift.json`, `audit.json`, `summary.json`/`eval.json`)
3. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike19_fisher_lut_deconv/SOP27_WHY_PEEL_GPU_STRIKE19.md` (prior peel & T1 false-bedrock list)
4. `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike19_fisher_lut_deconv/ASTRA_GPU_STRIKE19_REPORT.md` (to check how `S1` and `M2` were actually constructed!)

## Four Core Expectation Mismatches to Invert (SOP-25) & Peel to Bedrock (SOP-27)

1. **Mismatch 1 — Why did simultaneous Jacobi `M2` (`0.07873` hyper-val; `0.09394 / 0.08218 / 0.06139 / 0.06313` test) CRUSH all three sequential Gauss-Seidel arms (`GS1` `0.08062`, `GS2` `0.08080`, `GS_block` `0.08049`) on EVERY split?**
   - Inspect the exact code of `M2` (from Strike 19 / `candidate.py` / `factorial.py`) vs `GS1`/`GS2`/`GS_block`!
   - Isolate EVERY mathematical difference line by line:
     - Starting point (`S1` vs `A`): what exact scales were in `S1`? Did `S1` use multi-band/per-layer/per-band shrinkage or a different ridge/damping than `GS1`?
     - Penalty scheme (`λ = 0.05` uniform ridge vs `S1`/`M2` regularization/shrinkage/band weights).
     - Update operator: Simultaneous Jacobian vs Lower-Triangular Gauss-Seidel under finite calibration windows (`48 × 256` tokens) and hybrid Conv + Attention layers in `LFM3-1.7B`!
   - Write the EXACT 1-equation hidden assumption separating `M2` from `GS1`.

2. **Mismatch 2 — Why did `GS2` (`0.08080` hyper-val; worse on all 4 test splits) DEGRADE relative to `GS1` (`0.08062`), even with damping `GS2_damp` (`γ = 0.92`)?**
   - Inspect `results/drift.json` and per-layer scale trajectories (`GS1 -> GS2` vs `S1 -> M2`).
   - Distinguish: (a) finite-sample covariance overfitting on the 48 calibration windows, vs (b) spectral radius $\rho(J) > 1$ of the nonlinear student-covariance fixed-point map across deep residual/RMSNorm layers, vs (c) absence of multi-band shrinkage in `GS1`/`GS2`.
   - Apply T1–T4 false-bedrock sieve: is "Gauss-Seidel loses to Jacobi" **TRUE BEDROCK** or a **T1/T2 FALSE BEDROCK** caused by starting from `A` without multi-band shrinkage?

3. **Mismatch 3 — Why did `M2` drop Forward KL by `-4.17 pp` to `-6.03 pp` over `v1` on ALL 4 splits (`51/56` wins), YET reference-text PPL nudged slightly UP vs `v1` on all 4 splits (`38.17` vs `37.93`, `21.36` vs `21.35`, `5.95` vs `5.90`, `12.33` vs `12.29`)?**
   - Check `A` PPL vs `v1` PPL vs `M2` PPL vs `GS1` PPL in the primary JSONs!
   - Derive the exact decomposition:
     $$\mathrm{NLL}_{\text{ref}}(q) = H(p_{\text{ref}}, p_{\text{teacher}}) + \mathrm{KL}(p_{\text{teacher}} \| q) + \sum_y (p_{\text{ref}}(y) - p_{\text{teacher}}(y))\log \frac{p_{\text{teacher}}(y)}{q(y)}$$
     and check whether `M2` improves fidelity to the teacher's full distribution (especially lower-temperature / tail logits or entropy matching) while changing logit temperature slightly! Check if a 0-FLOP final-layer / `lm_head` or `embed_tokens` scale temperature calibration fixes PPL *and* drops KL further!

4. **Mismatch 4 — Why did `R` (reflection ratio) drop from `4.75–5.77` (`S1`) down to `3.26–3.52` (`M2` / `GS_block`), STILL staying above the `R = 3` quadratic linear-system threshold?**
   - Analyze per-layer drift in `results/drift.json` (`conv` vs `attn` vs `mlp` layers in `LFM3-1.7B`) to identify what the remaining `ΔR ≈ 0.26–0.52` above `3.0` is measuring (nonlinear SwiGLU/short-conv curvature? RMSNorm gain coupling? 16-centroid LUT quantization noise ceiling?).

## Mandatory SOP-22 Unlock Horizon (`U-1..U-5`) & Exact Design for `GPU_STRIKE21`
Produce concrete, falsifiable, zero-FLOP / zero-byte next-step hypotheses ranked by exact `EV/cost`, specifically answering what `GPU_STRIKE21` should run next:
1. **Cross-Architecture Transfer of `M2` (Local Student-Covariance):** Exact recipe + kill gates for `Gemma-4-E4B-IT` (where `v1` gave `-23.1%` with norm-fusion!) and `Dory-2.0-4B` (hybrid Mamba/SSM where `v1` gave `-19.8%`). Predict quantitatively whether `M2` will give a *larger* boost on `Dory-2.0-4B` (recurrent SSM state drift!) or `Gemma-4-E4B-IT` (deep 42-layer residual amplification!).
2. **Deconfounded `M2` vs `GS-from-S1` + `M3` (3rd Jacobi pass) + Damped `M2`:** Exact minimal ablation to settle `M2` vs `GS` cleanly without confounders.
3. **`local`-Mode 16-Centroid Joint `(s, c)` LUT Refit (from Strike 19 T1 catch!):** Exact mathematical update for refitting per-group/per-tensor 16 LUT centroids `c` under `W_teacher @ X_student` (`mode="local"`) instead of the contaminated `mode="teacher"`, keeping `0 B` storage overhead (just overwriting the existing 16-entry LUT codebook in-place!).

## Output Requirement
Write your complete report to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike20_gauss_seidel_deconv/SOP27_WHY_PEEL_GPU_STRIKE20.md`

Include exact `file:line` citations for every code inspection, exact numerical citations from primary JSONs, an explicit T1–T4 False-Bedrock Sieve table, and a crisp `GPU_STRIKE21` experimental spec table at the end. Keep concise (`<= 180` lines).
