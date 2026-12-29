# GPU Strike 19: Testing the `W3` Fisher-Orthogonality Theory + Multi-Pass Causal Propagation + Joint 16-Centroid LUT Deconvolution on `LFM3-1.7B` (`0` Extra Inference FLOPs)

## Scientific Motivation (Direct Follow-Up to `SOP27_WHY_PEEL_LFM3_3ARCH.md`)
In `GPU_STRIKE18` on `LiquidAI/LFM3-1.7B`, pure single-pass `G_X`-weighted group-ridge scale deconvolution (`Arm S`, untouched `norm_A`, `0 B` extra bytes, `0` extra inference FLOPs) cut forward KL by **`-20.21% / -21.90% / -15.74% / -15.49%`** across WikiText-2 2K/16K, GSM8K, and ARC-C (`S+R`: `-21.79% / -23.03% / -15.70% / -15.72%`).

Our SOP-27 Why-Peel (`scratch/sprint_dec24/gpu_strike18_lfm3_deconv/SOP27_WHY_PEEL_LFM3_3ARCH.md`) uncovered a striking quantitative anomaly:
- Across all 4 splits, the empirical reflection ratio $R = \Delta\mathrm{KL}(N_{\text{scale}}) / |\Delta\mathrm{KL}(S)|$ was **`4.75×` to `5.77×`** — strictly exceeding the pure-quadratic ceiling $R \le 3$ for $\eta \le 1$!
- Exact geometric decomposition along the logit-KL Fisher Newton direction $u^* = -H_{\mathrm{KL}}^{-1} g$ plus orthogonal component $v \perp_{H_{\mathrm{KL}}} u^*$ yields:
  $$\eta_{\text{naive}} = \frac{2(R-1)}{R+1} = \eta + \frac{\rho}{\eta} \in [1.30, 1.41], \qquad \rho = \frac{v^\top H_{\mathrm{KL}} v}{(u^*)^\top H_{\mathrm{KL}} u^*}.$$
- **Falsifiable Hypothesis:** Because `G_X`-weighted output SSE is misaligned with the downstream logit-KL Fisher metric `JᵀFJ`, `Arm S` carries **`ρ/η ≈ 0.30–0.41`** of wasted orthogonal curvature AND leaves **95.61%** of layer activation SSE outside the 1-pass fixed-centroid 1D scale tangent.

We now test **THREE orthogonal zero-extra-FLOP unlocks** (all holding all 153 packed 4-bit integer code matrices 100% byte-identical and using ZERO test-split data during fitting/selection!) in one clean, preregistered, causally ablated study on the exact same pinned `LiquidAI/LFM3-1.7B` (`f72dfe953f534820b0cbbbff63b003fd2d43ced5`) and exact same frozen splits as `GPU_STRIKE18`:

## Experimental Design (Working Dir: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike19_fisher_lut_deconv/`)
- **Strict Hardware, Offline & Guard Discipline:**
  - Read existing `gpu_strike18_lfm3_deconv/deliverable/` (`ridge.py`, `lut4.py`, `factorial.py`, `corpus.py`, `results/data.json`) to reuse the EXACT SAME pinned calibration (`0..47`), hyper-val (`48..55`), selection-val (`56..63`), and 4 test splits (Wiki 2K `8x256`, Wiki 16K `32x512`, GSM8K `8x256`, ARC-C `8x256`, 0 shared 8-grams / 64-char spans!).
  - Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, `HF_HUB_OFFLINE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`.
  - Wrap EVERY GPU invocation with:
    ```bash
    python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --wait-seconds 900 -- <cmd>
    ```
    (Wait 30s and retry calmly on RC=2.)
  - Verify `torch.cuda.memory_allocated() == 0` and post-exit `nvidia-smi < 50 MiB` after EVERY GPU stage!
  - `WEIGHTS=0` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/` (any staged checkpoint goes ONLY in `[REDACTED_SECRET:unix_home_path]/hf-releases/`).

### Arms to Test (All vs Exact `Arm A` LUT4 Baseline & `Arm S1` Single-Pass `G_X` Scale Baseline — Untouched `norm_A` First!)
1. **Control / Reference (`A`, `S1`, `N_S1`):** Verify exact reproduction of `GPU_STRIKE18` `A` (`0.1294 / 0.1129 / 0.0769 / 0.0807` KL) and `S1` (`-20.21% / -21.90% / -15.74% / -15.49%` KL, `R = 4.75–5.77`).
2. **Unlock 1 — Direct `W3` Falsifier: Damped Step `S_damp` + Output-Fisher-Weighted Scale Deconvolution (`F1` + Reflected Null `N_F1`):**
   - **Quick Diagnostic (`S_damp`):** On calibration validation windows `56..63`, test global damping $\gamma \in \{0.65, 0.80, 1.00\}$ on `S1`'s scale delta (`s_A + γ Δs_S1`) to immediately separate genuine `η > 1` overstep from genuine `ρ > 0` orthogonal Fisher misalignment! (If $\gamma < 1$ improves val KL, $\eta$ was slightly > 1; if $\gamma = 1$ stays optimal while $R > 3$, $\rho > 0$ orthogonal misalignment is causally confirmed!)
   - **Fisher-Weighted Scale Ridge (`F1`):** Strictly on calibration train windows `0..47`, compute exact diagonal **logit-KL Fisher output-row sensitivities** $w_{\ell, i} = \mathbb{E}_t\left[\left(\frac{\partial \mathrm{KL}(p_t \| q_t)}{\partial y_{\ell, t, i}}\right)^2\right]$ (or exact token-level Fisher weight $w_{\ell, t} = \left\|\frac{\partial \sqrt{2\,\mathrm{KL}_t}}{\partial y_{\ell, t}}\right\|_2^2$ via one clean backward pass of the student's KL loss against BF16 teacher logits on windows `0..47` — takes seconds on a `1.7B` model!).
   - Notice: because each output row $i$ solves its own scale ridge `min_{d_i} ∑_t w_{ℓ,t} ((y_{t,i} - ŷ_{t,i}) - Z_{t,i} d_i)^2 + penalty(d_i)` (token-Fisher weighting changes `G_X` to the **Fisher-weighted activation Gram** $G_X^{(F)} = X \operatorname{diag}(w_{\ell, t}^\beta) X^\top$, AND row-Fisher weighting reweights the shared-input pooled CV SSE across output channels $i$ by $w_{\ell, i}^\beta$!!).
   - Select $\beta \in \{0.0, 0.25, 0.5, 1.0\}$ strictly on calibration validation windows `48..55` (NEVER test splits!).
   - Construct reflected null **`N_F1`** (`2 s_A - s_F1`, untouched `norm_A`) and directly test the `W3` prediction:
     - **Does `F1` beat `S1` on KL AND reduce $R = \Delta\mathrm{KL}(N_{F1})/|\Delta\mathrm{KL}(F1)|$ below `S1`'s `4.75–5.77` toward `≤ 3.0`?!**
3. **Unlock 2 — Multi-Pass Causal Block-Coordinate Propagation (`M2`, `M3`, `0 B` extra bytes, `0` extra FLOPs):**
   - Run `P = 2` and `P = 3` sequential full-model marches where pass $p$ collects the ACTUAL deconvolved student activations $x_\ell^{(p-1)}$ from the rounded FP16 scales of pass $p-1$ and refits each layer's scales against teacher outputs (test on calibration val `48..55` whether teacher-trajectory target $y_\ell^T = W_\ell x_\ell^T$ vs local-operator target $W_\ell x_\ell^{(p-1)}$ wins — pick strictly on val `48..55`!).
4. **Unlock 3 — Joint `(Scale + 16-Centroid LUT Codebook)` Deconvolution (`C1`, `0` extra inference FLOPs!):**
   - Keeping all `153` packed 4-bit integer code tensors 100% byte-identical, inspect `lut4.py` and solve the exact closed-form `16 × 16` weighted least-squares problem for the 16-entry FP16 LUT codebook $c \in \mathbb{R}^{16}$ alternating with scale ridge (`2` alternating passes, with shrinkage $\lambda_c \|c - c_0\|_2^2$ chosen on val `48..55`):
     - Test BOTH **`C1_global`** (`16` shared FP16 centroids across all 153 projections = `32 B` total, exact **`0 B`** checkpoint delta!) AND **`C1_perproj`** (`153 × 16 × 2 B = 4,896 B`, `+0.00038%` storage, `0` extra inference FLOPs) on calibration validation windows `56..63`!
5. **Combined Best Arm (`BEST` & `BEST+R`, plus Matched Null `N_BEST`):**
   - Combine ONLY the unlocks that genuinely improve calibration validation KL (`windows 56..63`), then optionally fit final norm `+R` (same strictly-val-selected objective), and score the complete ablation table on ALL 4 test splits (**Wiki 2K**, **Wiki 16K**, **GSM8K OOD**, **ARC-C OOD**) + greedy 16-token exact matches!

## Promotion / Falsification Gates (Law-4 Honest!)
- **Direct `W3` Theory Verdict:** Report `W3_CONFIRMED` or `W3_FALSIFIED` with exact `S_damp` curve, `F1` vs `S1` KL deltas, and `R(F1)` vs `R(S1)` across all 4 splits!
- **Promotion Gate (`VERDICT: PROMOTE_V2` vs `NO_PROMOTE_KEEP_V1`):**
  - `PROMOTE_V2` ONLY if the strictly val-selected winner beats `GPU_STRIKE18` `S+R` (`21.79% / 23.03% / 15.70% / 15.72%` KL reduction) by **at least `+3.0 pp` absolute KL reduction** on Wiki 2K & Wiki 16K AND improves OOD GSM8K & ARC-C with `0/24` null wins, `0` extra inference FLOPs, `max_abs_logit_diff == 0.0`, and real NVML decode parity!
  - If `PROMOTE_V2`: stage `[REDACTED_SECRET:unix_home_path]/hf-releases/LFM3-1.7B-SphereMap-LUT4-Deconv-v2/` (with upstream LICENSE/NOTICE, `SHA256SUMS`, `apros 0/0` `README.md`, `0` leaks, cold GPU check).
  - If `< +3.0 pp` or falsified: DO NOT stage a v2 HF checkpoint — honestly report exact measured gains/obstructions (`NO_PROMOTE_KEEP_V1` or `FALSIFIED`) and seal the complete reproducible `deliverable/` (`R4` tests in all 3 modes, `SHA256SUMS`, `apros 0/0`).

## Output
Write a crisp, exact, evidence-backed report (<= 90 lines) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike19_fisher_lut_deconv/ASTRA_GPU_STRIKE19_REPORT.md`
Include: top-line `VERDICT`, `W3` diagnostic (`S_damp` + `F1` vs `S1` + reflection ratio `R`), full multi-arm test table (`A`, `S1`, `S_damp`, `F1`, `N_F1`, `M2/M3`, `C1_global`, `C1_perproj`, `BEST`, `BEST+R`, `N_BEST`) across all 4 splits, exact storage delta (`B`) and inference FLOP delta (`0`), cold-reload + NVML numbers if promoted, R4 test pass counts, and `SHA256SUMS`.
