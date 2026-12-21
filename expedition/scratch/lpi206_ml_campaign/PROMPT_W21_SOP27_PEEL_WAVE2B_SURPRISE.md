# Task: Mandatory `SOP-25 x SOP-27` Recursive Why-Peel & Four-Test False-Bedrock Sieve on Wave 2B (`Qwen3-0.6B-diffusion-bd3lm-v0.1`) Surprises

## Trigger
Automatic `SOP-25 x SOP-27` surprise/false-bedrock trigger fired on `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_WAVE2B_QWEN3_BD3LM.md` (compared against Wave 2A `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_HF_WAVE2A_OPEN_DCODER.md` and Wave 1B-2 `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/REPORT_W21_HF_WAVE1B2_BRAID_QWEN3.md`, plus our prior Why-Peel `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W21_HOLOSPHERE_DLLM_CONVERGENCE.md`).

## Three Concrete Expectation-Mismatch Surprises to Peel to Certified Bedrock
Read the primary reports AND raw JSON/measurement scripts under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/wave2b_bd3lm/` and `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/` (do NOT guess — inspect exact numbers and scripts!):

1. **Surprise A — `H128` Reversal Non-Replication:**
   - On `open-dcoder-0.5B` (Wave 2A), `H128-PCWSC-VB` **hurt** KL by `2.31x / 2.90x / 1.87x` vs unrotated `PCWSC-VB`.
   - On `Qwen3-0.6B-bd3lm` (Wave 2B), the `H128` reversal **failed to replicate** across all masking levels!
   - **Peel:** Why did the exact same `H128` operator flip sign between two 0.5B–0.6B Qwen-family dLLMs? Isolate in 1 exact mathematical inequality the controlling quantity (group size $g=32$ vs rotation block $B=128$, hidden/intermediate dimensions `896/4864` vs `1024/3072`, `q_norm`/`k_norm`, unprotected layer outlier kurtosis vs cross-group coherence, or empirical Hessian diagonal variance under PC-WSC ridge $a=0.15$!).
2. **Surprise B — `RandProt` Margin Collapse (`104.78x` on `open-dcoder-0.5B` -> `2.039x` on `Qwen3-0.6B-bd3lm`) Despite Identical `7,256x` Layer-2 Spike:**
   - Why did `Qwen3-0.6B-bd3lm` have a `7,256x` RMS spike at Layer 2 (`99.9956%` energy) AND `313x` at Layer 27, yet byte-matched random layer protection (`RandProt-Q4`) was only `2.039x` worse than `PCWSC-VB` (vs `104.78x` worse on `open-dcoder-0.5B`)? Check which layers `RandProt-Q4` happened to draw (seed luck? Did random draw include Layer 2 or 27?!) vs genuine architectural differences (`q_norm`/`k_norm`, block mask, layer-sensitivity Gini/concentration!).
3. **Surprise C — Discrete Absorbing-Mask Deadlock (`12.36%` Unresolved Masks + `0/5` Factual Accuracy in Block Diffusion `PACT`):**
   - Why did `PACT` achieve `5.148x` wall speedup and `1.032x` `D2` yet leave `12.36%` of tokens as unresolved `[MASK]` and score `0/5` on factual prompts?
   - Apply **Future-Back Inversion** directly onto **`LPI-239` (From-Scratch Bare-Metal Continuous Spherical Relaminarizing Diffusion with Externalized Language Codec)**: derive rigorously which part of Surprise C is merely a `T1` sampler stopping-rule bug (e.g., not forcing final-step unmasking) vs an irreducible `T4` structural obstruction of discrete absorbing-mask probability simplex diffusion that disappears when the core operates continuously on $\mathbb{S}^{d-1}$ with language conversion externalized!

## Mandatory `SOP-27` Four-Test False-Bedrock Sieve (`T1`–`T4`)
For EVERY layer of every surprise (A, B, C), explicitly run and tag:
- **`T1` (Prototype / Capacity / Bug / Seed Split):** Check exact code & random draws in `wave2b_bd3lm/` (e.g., did `RandProt` draw Layer 2/27? Did `H128` apply to the same projections in Wave 2A vs Wave 2B? Did `PACT` miss a forced final unmask?).
- **`T2` (Basis / Metric / Representation Swap):** Check whether the effect survives switching metric (KL vs L2 logit error vs top-1 vs per-group dynamic range ratio $\max|x_g|/\text{rms}(x_g)$).
- **`T3` (Dual / Quotient / Inversion Flip):** Flip the lens (group-quantized signal variance vs Hessian condition number; discrete absorbing simplex vs continuous spherical flow; post-hoc quantization vs native spherical training `MACRO`/`eigen-swa`).
- **`T4` (Explicit True-Bedrock Certificate or `OPEN_BOUNDARY` / `FALSE_BEDROCK_SUSPECT`):** Derive exact closed-form algebraic inequalities (verified with a quick exact-rational / small `numpy` / `fractions.Fraction` check in `scratch/lpi206_ml_campaign/wave2b_bd3lm/peel_verify.py` — ZERO heavy PyTorch model loads!) certifying the true mathematical condition for:
  1. When orthogonal block rotation $H_B$ (`B > g`) reduces vs amplifies group-quantized GPTQ/PC-WSC distortion,
  2. When layer-importance concentration guarantees Value-Brake protection dominates random protection,
  3. Exact architectural requirements for **`LPI-239`** (our from-scratch bare-metal C++20 spherical relaminarizing architecture with externalized language codec) so it NEVER inherits Surprises A, B, or C!

## Rules
- **ZERO heavy PyTorch model downloads/loads** — read existing JSONs/logs/scripts under `wave2b_bd3lm/` and run lightweight exact-math/Python verification only (`python3 -I -B`, `0` bare `assert`s).
- **ZERO em dashes (`—`)** anywhere in the report.

## RESUME NOTE (CRITICAL — DO NOT REDO FINISHED WORK)
`scratch/lpi206_ml_campaign/wave2b_bd3lm/peel_verify.py` (38.6 KB) ALREADY EXISTS from the previous pass! Inspect and run it directly via `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B scratch/lpi206_ml_campaign/wave2b_bd3lm/peel_verify.py` (fixing only if an error occurs), capture its verified exact-math/rational outputs, and IMMEDIATELY write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W21_WAVE2B_H128_AND_MASKS.md` (zero em dashes!).

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/lpi206_ml_campaign/SOP27_WHY_PEEL_W21_WAVE2B_H128_AND_MASKS.md` containing:
1. Exact `T1`–`T4` forensic diagnosis of Surprises A, B, and C (citing exact lines/files/values from `wave2b_bd3lm/` and Wave 2A).
2. Certified bedrock inequalities (`CERTIFIED_BEDROCK`) and explicit `OPEN_BOUNDARY` / `FALSE_BEDROCK_SUSPECT` tags (zero hand-waving!).
3. **Direct Design Constraints for `LPI-239` (Stage-2 Architecture Ping-Pong):** exact equations and invariants the from-scratch bare-metal C++20 architecture must satisfy to eliminate outlier birth, rotation-group mismatch, and absorbing-mask deadlock from step 0.
