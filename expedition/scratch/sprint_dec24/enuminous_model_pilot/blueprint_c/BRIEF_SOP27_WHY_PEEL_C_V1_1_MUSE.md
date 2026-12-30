SINGLE agent; 0 workflow tools.

# Independent SOP-25 x SOP-27 Why-Peel: LPI-420 Blueprint C v1.1 (`LFM3-1.7B` `SphereMap LUT4 x enuminous/Rotation` + `RSI`)

## Mission & Strict Rules
- You are an independent CPU-only (`CUDA_VISIBLE_DEVICES=""`) analyst performing a rigorous **SOP-25 (Expectation-Mismatch Inversion) x SOP-27 (Recursive "Why?" Peeling + T1-T4 False-Bedrock Sieve)** on **Blueprint C v1.1** (`# VERDICT: KILLED_STAGE1`).
- **Strictly read-only on frozen files:** Do NOT edit any existing file in `blueprint_c/`. Write ONLY one new file:
  `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/SOP27_WHY_PEEL_LPI420_C_V1_1.md`
- **No GPU / no `[REDACTED_SECRET:unix_home_path]/hf-releases` needed:** Work solely from the files inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/` (including `ASTRA_LPI420_STAGE1_C_V1_1_REPORT.md`, `stage1_c_v1_1.json`, `pilot_c_stage1.py`, `stage1_runtime.py`, `checks_gpu_v1_1/` JSONs/logs).
- Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (with `CUDA_VISIBLE_DEVICES=""`) or `python3 -I -B` ONLY for lightweight CPU analysis of JSON/log/math numbers (zero model loading, zero torch GPU).

## Questions to Peel to Certified Bedrock (5+ Why Layers, T1-T4 Sieve)
1. **Why did `D H_64/8` (`theta = 0`) produce 99.31% of the held-out KL drop (`0.02639 -> 0.00550`, a 4.80x reduction across 96/96 rows on all 3 studies) while only cutting relative Frobenius error by ~6% (`0.099-0.102 -> 0.0940`)?**
   - Inspect `pilot_c_stage1.py` and `stage1_runtime.py` to see exact LUT4 quantization geometry (`S_16`, block size, per-row vs per-block scaling, activation vs weight outliers, Hessian/kurtosis amplification `E[(delta W h)^2]` vs `||delta W||_F^2`).
2. **Why did `theta = 0` (`D H_64/8`) exhibit a 20x spike in midpoint ties (`347` vs `17` for `T = I` and `13` for both `rot_rsi` and `rot_random`), and does dyadic lattice alignment explain part or all of the remaining `2.6%` (`0.00550 -> 0.00536`) Givens gain?**
   - Check the exact arithmetic of `H_64 / 8` on BF16 weights vs `S_16` LUT4 decision boundaries, and check whether ANY tiny irrational/non-dyadic angle perturbation (even fixed non-dyadic `theta != 0`, zero search!) eliminates the 347 ties and matches `rot_random` (`0.005383`) / `rot_rsi` (`0.005357`)!
3. **Why did `rot_rsi` (`8/64` accepted, sparse: only `6/16` angles nonzero) beat `rot_random` (`2/64` accepted, `16/16` nonzero) on calibration KL AND on all 3 held-out studies' mean KL, YET fail the `[49]` paired bootstrap (`-6.8e-5`, `-1.3e-4`, `-1.1e-4`), lose NLL to `rot_random` on GSM8K (`-0.0067`) and ARC-C (`-0.0063`), and score `TURTLE = 0.0258`?**
   - Separate (a) **signal ceiling** (`R_theta` only operates within 4 pairs or 16 angles of a 2048/7680-dim block-64 transform — compute the exact fraction of degrees of freedom of `SO(64)` or `SO(7680)` spanned by 16 angles across 4 layers!), (b) **objective mismatch / variance** (`KL` vs `NLL` bias-variance tradeoff near teacher NLL `3.038 / 3.831 / 5.084`), and (c) **sample-size / effect-size physics** (`~2.6e-5` nats across 96 rows).
4. **Why did forward throughput drop to `91.69%` (RSI) and `91.97%` (random) vs the `>= 95%` gate?**
   - Inspect `stage1_runtime.py` to see EXACTLY how `T = blockdiag(R_theta) D blockdiag(H_64/8)` is applied at inference time (`x @ T^T` online matmul vs fast FWHT `O(d log d)` vs fused CUDA kernel vs foldable weight-only rotation in `LFM3-1.7B`'s FFN/attention architecture!).
   - Critically: Can `D H_64/8` or `R_theta D H_64/8` be folded into adjacent weights on `LFM3-1.7B`'s FFN down projections (answer: check SwiGLU/SiLU nonlinearity!), OR where in `LFM3-1.7B` / `Qwen2.5-1.5B` CAN orthogonal rotations be fused with zero or `<1%` runtime tax?
5. **T1-T4 Sieve Verdict & Repaired Blueprint C2 / Convergence with `SphereMap`:**
   - Classify the Stage-1 KILL under the T1-T4 False-Bedrock Sieve (`T1` prototype friction, `T2` confounding/proxy mismatch, `T3` parameter/DOF starvation, `T4` false bedrock vs true structural impossibility).
   - State concretely:
     (a) Does the **4.80x KL reduction from `D H_64/8` alone** (`0.02639 -> 0.00550`, `96/96` wins on all 3 studies, C4 en NLL beating BF16 teacher!) represent an immediate actionable upgrade for our `SphereMap LUT4` / `Moissanite-Labs/kernels` stack (with fused CUDA FWHT, zero search needed)?
     (b) What exact structural change would `enuminous/Rotation` + `enuminous/RSI` need to produce a genuine `> 0.0002` KL / `>= 95%` throughput win OVER `theta = 0` (or is 16-angle post-Hadamard Givens search fundamentally near the Gaussian-isotropic quantization floor where further orthogonal tweaking has `O(1/d)` ceiling)? Give exact quantitative bounds!

## Output Format
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/blueprint_c/SOP27_WHY_PEEL_LPI420_C_V1_1.md` starting with:
`# SOP-25 x SOP-27 Why-Peel: LPI-420 Blueprint C v1.1`
followed by a crisp executive verdict line stating the T1-T4 classification, exact quantitative decomposition, DOF/geometry analysis, midpoint-tie arithmetic proof, throughput bottleneck isolation, and concrete recommendation (`KEEP_H64_FOR_SPHEREMAP` / `DESIGN_C2` / `CERTIFIED_BEDROCK_CEILING`). Keep it sharp, exact, zero fluff, zero hallucinated numbers.
