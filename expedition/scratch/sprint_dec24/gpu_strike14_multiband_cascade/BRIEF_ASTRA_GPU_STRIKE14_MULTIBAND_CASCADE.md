# GPU_STRIKE14: Zero-FLOP Multi-Band Per-Group Cascade Scale Deconvolution & 4-Pass Cavity Calibration on `Dory-2.0-4B-SphereMap-v4-LUT4`

You are executing on a real NVIDIA RTX 3080 Laptop GPU (8 GiB VRAM, `SM_86`) via `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`.
**STRICT WORKSPACE & HYGIENE RULES:**
- Write ALL code, logs, diagnostics, and reports under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike14_multiband_cascade/` (`deliverable/` for clean self-contained reproduction scripts + results + `README.md` + `SHA256SUMS`).
- **`WEIGHTS=0` inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`:** NEVER save `.safetensors`, `.bin`, `.pt`, or `.pth` checkpoints inside `expedition/`. If (and ONLY if) ALL promotion kill gates `K-1..K-4` PASS, stage the folded safetensors checkpoint under `[REDACTED_SECRET:unix_home_path]/hf-releases/Dory-2.0-4B-SphereMap-v4-LUT4-Deconv/` (preserving tokenizer/config/upstream license + `SHA256SUMS`) and verify exact bit-for-bit reload invariance (`max_logit_diff == 0.0`) from disk! Otherwise do NOT write a checkpoint.
- **ALWAYS wrap every GPU run** via:
  `time env PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True HF_HUB_OFFLINE=1 python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 12 --require-gpu-idle --wait-seconds 600 --timeout-seconds 1800 -- "$HOME/.venvs/aletheia-gpu/bin/python3" -I -B <script>`
- Confirm clean GPU teardown at exit (`torch.cuda.memory_allocated() == 0`, `nvidia-smi < 50 MiB`).
- Do NOT modify the cached original `Dory-2.0-4B-SphereMap-v4-LUT4` or BF16 teacher files on disk (verify pre/post SHA-256 unchanged).

## Scientific Origin (`SOP-25` Inversion of Strike 13)
In Strike 13 (`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike13_medium_cascade_flatfield/deliverable/`), fitting a SINGLE scalar flat-field gain per output channel on ONLY `{o_proj, down_proj}` on pass 1 of the 52 physical layers already cut:
- ID KL (`WikiText-2 test`): `0.051950 -> 0.045806` (`-11.83%`), ID PPL `21.016 -> 20.934`, ID top-1 `87.99% -> 88.28%`
- OOD KL (`GSM8K test`): `0.039431 -> 0.035605` (`-9.702%`, improved on 8/8 windows!), OOD top-1 `93.36% -> 94.14%` (`+0.78 pp`)
- Matched permuted null worsened BOTH splits (`OOD KL 0.042085`), proving real channel-aligned physics.

Strike 13 exposed **three exact structural bottlenecks** that capped it at `-9.70%`:
1. **1D Row-Scalar Bottleneck (99.22% Orthogonal Residual):** `SphereMap-v4-LUT4` ALREADY stores **per-group FP16 scales** `w_scales[c, b]` for every output row $c$ and input group $b = 1, \dots, G$. Multiplying all $G$ scales by a single scalar $g_c$ only projects quantization error onto a 1D line $\sum_b z_{c,b}$, throwing away $G-1$ existing zero-byte, zero-FLOP degrees of freedom!
2. **Untouched Pre-Nonlinearity Projections (5/7 Linears):** Strike 13 only adjusted `{o_proj, down_proj}` and never deconvolved `{q_proj, k_proj, v_proj, gate_proj, up_proj}` whose quantization errors pass through nonlinear softmax / SiLU and cannot be undone downstream!
3. **Pass-1-Only Freeze in the 4-Pass Looped Cavity (`layers 15..38`):** Relative RMSE doubled on loop passes 2 & 3 (`12.39% -> 24.58% -> 20.51% -> 10.53%` at layer 38 exits), yet Strike 13 fit layers `15..38` only on pass 1!

## Exact Mathematical Operator: Multi-Band Per-Group FP16-Folded Cascade Deconvolution
Inspect the exact `SphereMap-v4-LUT4` weight & scale tensor layout from Strike 13's loader (`deliverable/eval_arms.py` / `calibrate_cascade.py`) first so every index and scale convention is 100% exact.
For any quantized linear projection with group scales $s_{c,b}^{(0)}$ ($b = 1, \dots, G$):
$$\hat{y}_c(t) = \sum_{b=1}^{G} g_{c,b} \, z_{c,b}(t), \qquad z_{c,b}(t) = \sum_{j \in \mathcal{G}_b} \hat{W}_{c,j}^{(0)} x_j(t)$$
Decompose $\mathbf{g}_c = (1 + \alpha_c)\mathbf{1} + \boldsymbol{\eta}_c$ with $\mathbf{1}^\top \boldsymbol{\eta}_c = 0$ (so $\lambda_{\eta} \to \infty$ reduces **EXACTLY** to Strike 13's scalar gain!).
Solve the exact closed-form empirical-Bayes / ridge normal equations per output row $c$ on calibration tokens $t = 1, \dots, T$ (WikiText-2 train ONLY, strictly zero held-out leakage):
$$\min_{\alpha_c, \, \boldsymbol{\eta}_c} \sum_{t=1}^{T} \left( e_c(t) - \alpha_c \hat{y}_c^{(0)}(t) - \mathbf{z}_c(t)^\top \boldsymbol{\eta}_c \right)^2 + \lambda_\alpha \tau_c \alpha_c^2 + \lambda_\eta \frac{\tau_c}{G} \|\boldsymbol{\eta}_c\|_2^2$$
where $e_c(t) = y_c^{\text{ref}}(t) - \hat{y}_c^{(0)}(t)$ is the exact residual against the BF16 teacher target (in cascade mode, driven by the actual earlier FP16-folded quantized layers!), and $\tau_c = \sum_t (\hat{y}_c^{(0)}(t))^2$ (or trace-normalized group energy $\operatorname{tr}(Z_c^\top Z_c)$) makes $(\lambda_\alpha, \lambda_\eta)$ dimensionless and scale-invariant.
- **Anti-Overfitting Gate (MANDATORY):** Select $(\lambda_\alpha, \lambda_\eta)$ per projection (including $\lambda = \infty$ / no-op fallback!) strictly via **8-fold Leave-One-Window-Out CV** across the 8 WikiText-2 train windows (using fast Woodbury/rank-downdate or precomputed per-window Gram matrices $G^{(w)}_c = Z^{(w)\top}_c Z^{(w)}_c$ and $r^{(w)}_c = Z^{(w)\top}_c e^{(w)}_c$, which costs almost zero RAM and runs in seconds on GPU!).
- **Strict FP16-Folded-In-Place Cascade:** Immediately write $s_{c,b}^{\text{new}} = \text{fp16}(\text{clip}(g_{c,b}, g_{\min}, g_{\max}) \cdot s_{c,b}^{(0)})$ (rejecting NaN/Inf/subnormal overflow) into the model's `w_scales` tensor BEFORE forwarding to the next layer!
- **4-Pass Joint Cavity Fit for Recurrent Layers (`15..38`):** Accumulate the per-window Gram matrices $(G^{(w)}_c, r^{(w)}_c)$ across ALL 4 loop visits of each physical layer `15..38` (with optional 2 outer cavity sweeps, keeping whichever has lower calibration LOO-CV MSE) so the shared physical weights serve all 4 optical bounces!
- **Note on Calibration Budget:** First verify exact reproduction of Strike 12/13 baselines on the EXACT Strike 12/13 splits (`WikiText-2 train` 2,048 tokens for calibration, `WikiText-2 test` 2,048 tokens for ID, `GSM8K test` 2,048 tokens for OOD). You may also test ONE pre-specified wider calibration arm (`8,192` WikiText-2 train tokens, strictly disjoint from WikiText-2 test!) if 2,048 tokens is statistically variance-limited for $G$ groups — report BOTH `T=2048` (strict apple-to-apple vs Strike 13) and `T=8192` (if run) transparently!

## Causal Ablation Ladder (Run ALL Arms Cleanly)
Reproduce Strike 12/13 token SHA-256 hashes and baselines verbatim first, plus if a 3rd disjoint OOD text split is already cached locally (e.g. from HF cache offline, no network), optionally evaluate it too — NEVER download online (`HF_HUB_OFFLINE=1`).
1. **Baseline A:** Unmodified `Dory-2.0-4B-SphereMap-v4-LUT4` (exact match to Strike 12/13: `ID PPL 21.016`, `ID KL 0.051950`, `OOD PPL 5.1309`, `OOD KL 0.039431`).
2. **Baseline B (Strike 13 Reference):** Folded Scalar Cascade Wiener on `{o_proj, down_proj}` pass-1 only (`OOD KL ~0.035605`).
3. **Arm 1 (All-7 Scalar Cascade):** Scalar Cascade Wiener extended to ALL 7 linear projections `{q, k, v, o, gate, up, down}` (0 B, 0 FLOPs).
4. **Arm 2 (4-Pass Joint Cavity Scalar Cascade):** Same as Arm 1, but layers `15..38` fit jointly across all 4 loop passes (0 B, 0 FLOPs).
5. **Arm 3 (Multi-Band Per-Group FP16-Folded Cascade — MAIN):** Per-group `w_scales[c, b]` LOO-CV ridge deconvolution across all 7 projections + 4-pass joint cavity (0 B, 0 FLOPs). (Also log per-projection-type contribution & how much of Strike 13's `99.22%` orthogonal branch residual is eliminated!)
6. **Arm 4 (Arm 3 + Zero-FLOP Final `norm.weight` Fold):** Fold a scalar/per-channel gain calibration into `model.norm.weight` (zero extra bytes, zero extra FLOPs, NO additive bias!) — verify whether it beats Strike 12 `diag_affine` OOD PPL (`5.1079`) AND crushes OOD KL simultaneously.
7. **Arm 5 (Matched Permuted-Group Null):** Take the winning multi-band arm's per-group updates $\delta g_{c,b}$ and permute them across groups/channels within each layer (fixed seed `14005`, verifying exact sorted multiset equality before FP16 rounding). MUST degrade both ID and OOD KL vs Baseline A!

## Preregistered Promotion Kill Gates (ALL 4 MUST PASS for `PROMOTE` & Staging)
- **K-1 (Decisive OOD + ID Win):** Best zero-FLOP candidate achieves **`>= 15.0%` reduction in OOD forward KL** vs Baseline A (`OOD KL <= 0.033516`), beats Baseline A AND Strike 12 `diag_affine` (`OOD PPL < 5.107906`, `ID PPL < 20.966580`), beats Baseline A on BOTH ID & OOD Top-1, improves OOD KL on **8/8 held-out windows**, AND Permuted-Group Null (Arm 5) is strictly worse than Baseline A on BOTH ID & OOD KL.
- **K-2 (Causal Ablation Monotonicity / Mechanism):** Multi-Band Per-Group Cascade (Arm 3) strictly beats Scalar Cascade Baseline B on OOD KL AND measurably reduces Strike 13's `99.22%` local orthogonal branch residual on calibration.
- **K-3 (True Zero-Overhead & Bit-Exact Reload Invariance):** **0 extra bytes** (identical safetensors tensor names, shapes, and dtypes), **<= 1.0% decode speed delta** (paired alternating CUDA events, 4 pairs, 8 warmup + 64 timed tokens + real NVML power/energy `nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`), AND **exact bit-for-bit reload invariance (`max_logit_diff == 0.0`!)** between in-memory folded weights and the saved-and-reloaded safetensors checkpoint!
- **K-4 (Verification & Prose Hygiene):** Unit tests covering group-scale linearity, LOO-CV no-leakage, multiset-exact null permutation, FP16 fold safety, and bit-exact reload pass in all 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, 0 bare `assert`s). `deliverable/README.md` + final report pass `python3 -I -B [REDACTED_SECRET:unix_home_path]/Projects/expedition/scripts/verify_apros_gate.py --dupes --strict` (`0` fails, `0` warns) with zero internal IDs (`Track S*`, `LPI-*`, `SOP-*`, `EXP-*`, `GPU_STRIKE*` in README). `deliverable/SHA256SUMS` 100% OK.

## Required Outputs
1. Clean self-contained code + results + `README.md` + `SHA256SUMS` in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike14_multiband_cascade/deliverable/`.
2. Concise verdict report (`<= 65` lines) at `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike14_multiband_cascade/ASTRA_GPU_STRIKE14_REPORT.md` with verdict (`PROMOTE` or `NO_RELEASE`), full 7-arm scorecard table (exact numbers), kill-gate table (`K-1..K-4`), orthogonal-residual & 4-pass cavity breakdown, paired CUDA-event speed + NVML energy table, and staged HF path (if `PROMOTE`).
