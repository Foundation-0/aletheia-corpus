SINGLE agent; 0 workflow tools.

# SOP-25 & SOP-27 Why-Peel: `GPU_STRIKE24` Gemma-4 Paired 2x2 Readout Ablation & KL-vs-PPL Entropy Inversion

**CPU-ONLY! Do NOT allocate the GPU (`CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1`). Do NOT edit any files in `gpu_strike24_gemma4_readout_2x2/`.**

## Primary Evidence (READ T⁰ files directly!)
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike24_gemma4_readout_2x2/ASTRA_GPU_STRIKE24_REPORT.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike24_gemma4_readout_2x2/deliverable/PROTOCOL.md`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike24_gemma4_readout_2x2/deliverable/results/by_split.csv`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike24_gemma4_readout_2x2/deliverable/results/by_window.csv`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike24_gemma4_readout_2x2/deliverable/results/selection.json`
- `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike24_gemma4_readout_2x2/deliverable/results/decision.json`
- The readout / norm code used by `GPU_STRIKE24` (check `deliverable/` scripts in `gpu_strike24_gemma4_readout_2x2/` so you see the exact Gemma-4 RMSNorm formula, softcap `30 * tanh(z/30)`, and how `scalar α = 0.9566873312` is applied!).
- Context on the 3-architecture campaign: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portal_projectdxai_math/ASTRA_PROJECTDXAI_QUANT_AND_3ARCH_WHY_PEEL.md`.

## Core Expectation Mismatches to Peel to Bedrock (`SOP-25` + `SOP-27` T1–T4)
1. **The `α = 0.9567 < 1` Entropy Inversion Paradox:**
   - On FRESH (`22,528` targets): `J_local_80` has student entropy `H = 1.369456`, `NLL = 4.169681` (`PPL = 64.695`), `Pool KL = 0.04408233`.
   - Applying the 1-DOF `scalar α = 0.9566873312` cut `Pool KL` to `0.04198061` (`-3.9%` vs `B3`, `ARC-C KL = 0.03740475`, almost matching the 2,560-DOF diagonal `F0_R0` `0.03739079`!) — **YET `H` DROPPED from `1.369456` to `1.299043`** and `F0_R0` dropped `H` even further to `1.263576` while raising `NLL` to `4.277601` (`PPL = 72.067`)!
   - **Peel this to exact algebra:** WHY did `α = 0.9567 < 1` **DECREASE** student entropy `H` instead of increasing it? Inspect the exact Gemma-4 RMSNorm parameterization (e.g., is `w` centered around `0` via `(1 + w)` with negative mean, or is `scale` multiplied before/after `1 + w`, or is `J80` already shrunk/inflated?) and verify numerically with a tiny read-only Python check on `by_split.csv` / `by_window.csv` / code!
2. **Exact KL-vs-PPL Pareto Law (`F0_R0` vs `F0_R05` vs `F05_R0` vs `F05_R05` vs `scalar` vs `B3`):**
   - Look at the fresh Pareto frontier across the 2x2 grid + scalar:
     - `J_local_80`: `KL 0.04408, PPL 64.70, H 1.369`
     - `F05_R05`: `KL 0.04393, PPL 63.34` (beats B3 PPL `65.71` by `-2.37`!), `H 1.351`
     - `B3`: `KL 0.04369, PPL 65.71, H 1.345`
     - `F05_R0`: `KL 0.04227, PPL 66.65, H 1.322` (`48/56` wins vs B3!)
     - `F0_R05`: `KL 0.04213, PPL 67.26, H 1.319` (`48/56` wins vs B3!)
     - `scalar`: `KL 0.04198, PPL 67.78, H 1.299` (`47/56` wins vs B3!)
     - `F0_R0`: `KL 0.04154, PPL 72.07, H 1.264` (`49/56` wins vs B3!)
   - Compute the exact empirical correlation across `by_window.csv` (`1,232` rows!) between `ΔKL`, `ΔNLL`, `ΔH`, and split (`WikiText-2`, `Wiki 16K`, `GSM8K`, `ARC-C`)! Specifically:
     - Why is `ΔKL` negatively correlated with `ΔNLL` (`PPL`) along this 1D temperature/entropy manifold?
     - Can ANY readout on frozen `J_local_80` simultaneously beat `B3` on **BOTH** `Pool KL` AND all 4 `PPL` splits + `GSM8K KL`, or is there a strict convex Pareto obstruction on frozen `J_local_80` (especially given `GSM8K` window 2 where `J80` already trailed `B3` by `+0.013640 KL`)?
     - What exact mechanism caused `null_B3` (which retained the challenger norm!) to beat `B3` on WikiText-2 windows 4 and 7 (`2/56`)? Does this prove the `null_B3` protocol should evaluate `null_B3` with **B3's own norm** (isolating scale reflection from readout recalibration), or did it expose a genuine scalar temperature artifact?
3. **3-Architecture Synthesis & Concrete Next-Move Decision:**
   - Synthesize across **all 3 architectures** (`LFM3-1.7B` v2 SHIPPED, `Dory` `KEEP_V1`, `Gemma-4-E4B-IT` `KEEP_V1` across S23+S24): what is the certified invariant law (`T1–T4` table) distinguishing when post-quantization deconvolution + readout calibration beats `B3` vs hits a Pareto/scalar-temperature wall?
   - Recommend whether to: (a) stop Gemma-4 frozen-`J80` readout tuning and publish the complete 3-architecture + 2x2 readout study honestly to `Moissanite-Labs/kernels` + M1 Max `#52` ping-pong, OR (b) test ONE single falsifiable hypothesis (only if an exact algebraic lever beats the Pareto wall!).

## Output
Write a crisp, mathematically exact report (`<= 80 lines`) to:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/gpu_strike24_gemma4_readout_2x2/SOP27_WHY_PEEL_GPU_STRIKE24.md`
Include: exact RMSNorm / entropy-inversion derivation, window-level CSV correlation numbers, T1–T4 sieve table, and concrete recommendation (no fluff, zero em dashes if clean prose).
