SINGLE agent; 0 workflow tools.

# Task: Independent SOP-25 x SOP-27 Recursive Why-Peel & T1-T4 False-Bedrock Sieve on LPI-420 Blueprint B v1.1

Work in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/`.

## Strict Constraints
- **CPU-only!** Always set `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1 PYTHONDONTWRITEBYTECODE=1` and use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B`. Do NOT touch CUDA, GPU locks, or Lean.
- **Immutable Artifacts:** Do NOT modify ANY existing file (`pilot_stage1*.py`, `stage1*.json`, `SHA256SUMS*`, `ASTRA_LPI420_*`, `blueprint_a/`, `blueprint_c/`, or anything inside `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-byte-stage1-v1_1/`). Put ALL diagnostic scripts and outputs strictly under `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/why_peel_b_v1_1/`.
- **WEIGHTS=0 inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/`:** Save only small JSON/MD diagnostics, zero `.pt/.pth/.safetensors/.bin` files.
- **Zero bare `assert`s** in any Python script you write; verify your diagnostic script runs cleanly under `-I -B` (and R4 parity on a fast check).

## Context & Expectation Mismatch (`SOP-25`)
Blueprint B v1.1 completed 3,072 AdamW steps cleanly on RTX 3080 Laptop GPU (`cold reload max_abs_diff = 0.0`, `ASTRA_LPI420_STAGE1_B_V1_1_REPORT.md`):
- **Treatment `(1,0)` LOST to BOTH Plain `(0,0)` and Stale `(0,1)` on ALL 3 studies:**
  - `GSM8K`: Treatment `2.470191`, Plain `2.463194`, **Stale `2.462678`** (`Δ plain = -0.00700`, `Δ stale = -0.00751`)
  - `ARC-C`: Treatment `2.279547`, Plain `2.275017`, Stale `2.275045` (`Δ plain = -0.00453`, `Δ stale = -0.00450`)
  - `C4 en`: Treatment `2.579627`, Plain `2.576150`, **Stale `2.572714`** (`Δ plain = -0.00348`, `Δ stale = -0.00691`)
- **Expectation Mismatch:** Not only did Treatment lose (`macro ΔNLL = -0.006318`, `TURTLE = -0.286727`), **Stale `(0,1)` actually beat Plain `(0,0)` on BOTH C4 en (`-0.00344`) and GSM8K (`-0.00052`)!**

## Required Diagnostic Peels (Inspect Exact Code + Frozen Checkpoints in `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-byte-stage1-v1_1/`)
1. **Exact Operator & Index Audit (`T1`):**
   - Read `pilot_stage1_v1_1.py` in full to transcribe the EXACT equation for `r_{t,ℓ}`, `r_{t-1,ℓ}`, slot `j = t - ℓ + 1`, lag set `ℓ ∈ {3,7,12,23}`, amplitude `4`, power `4`, which layers/heads receive the bias, and how `r_{t,ℓ}` is computed from raw bytes or embeddings.
   - Check explicitly for any off-by-one shift between `r_{t,ℓ}`, `r_{t-1,ℓ}`, and target byte `x_{t+1}` vs `x_{t-ℓ+1}`, `x_{t-ℓ}`, `x_{t-ℓ+2}`.
   - Compute exact empirical statistics on the held-out studies (and WikiText-2 train sample): distribution of `r_{t,ℓ}` vs `r_{t-1,ℓ}` (mean, std, quantiles, `4 r^4` quantiles), AND exact empirical hit rate `P(x_{t+1} == x_j | r_{t,ℓ} > τ)` vs `P(x_{t+1} == x_j | r_{t-1,ℓ} > τ)` for `j ∈ {t-ℓ, t-ℓ+1, t-ℓ+2}`!
2. **Exact 3×4 Counterfactual Swap Matrix (`T3` Dual/Inversion — CRITICAL!):**
   - Load all 3 frozen `.safetensors` checkpoints (`treatment`, `plain`, `stale`/`sham`) from `[REDACTED_SECRET:unix_home_path]/hf-releases/LPI-420-byte-stage1-v1_1/` on CPU.
   - Evaluate EVERY frozen checkpoint under FOUR inference-time bias modes across ALL 3 studies (`GSM8K`, `ARC-C`, `C4 en`, 256 rows each — should take ~15-30 s total on CPU for a 1.34M model!):
     - `(u,v) = (1,0)` (current bias)
     - `(u,v) = (0,0)` (zero / plain bias)
     - `(u,v) = (0,1)` (stale bias)
     - `(u,v) = (-1,0)` (sign-flipped repulsion bias!)
   - Also test a quick scalar gain sweep `c ∈ {0.0, 0.25, 0.5, 1.0, 2.0, 4.0}` on the frozen `plain` and `treatment` models (strictly diagnostic, NOT for reporting a new claim!).
   - This IMMEDIATELY separates:
     (a) **Inference-time bias harm** (does turning OFF `(1,0)` on trained Treatment improve or hurt it? Does turning ON `(1,0)` on trained Plain hurt Plain?)
     (b) **Training-time regularization / optimization effect** (does trained Stale STILL beat Plain when evaluated at `(0,0)`, or ONLY when evaluated at `(0,1)`?!)
3. **Byte-Class, Position & Trained-Weight Tomography (`T2` Basis/Metric Swap):**
   - Decompose `ΔNLL(Plain - Treatment)` and `ΔNLL(Plain - Stale)` by:
     - Query position `t < 24` (where lags aren't all active) vs `t >= 24`
     - Whether ANY of the 4 successor slots `j = t-ℓ+1` actually equals the target byte `x_{t+1}` (repeat-hit positions vs non-match positions!)
     - High-bias queries (`max_ℓ 4 r_{t,ℓ}^4 > 1.0`) vs near-zero-bias queries (`< 0.1`)
   - Compare frozen parameter norms / attention statistics (`Q, K, V, O` norms per block/head, mean attention entropy, attention mass on `j = t-ℓ+1` vs `j = t`) across Treatment, Plain, and Stale to see whether Treatment's weights distorted to compensate for the fixed `+4 r^4` bias.
   - Compare `Moth` continuous lag similarity `r_{t,ℓ}` against exact discrete byte-ngram match `1[x_t == x_{t-ℓ}]` and `1[x_{t-1:t+1} == x_{t-ℓ-1:t-ℓ+1}]`: what is the exact precision/recall for predicting `x_{t+1} == x_{t-ℓ+1}`?
4. **Recursive "Why?" Peel to Certified Bedrock (`T4`):**
   - Peel layer by layer (`Why 1 -> Why 2 -> Why 3 -> ...`) until hitting either:
     - an explicit **true-bedrock certificate** (e.g., exact information-theoretic/statistical proof that unlearnable scalar lag-similarity bias at fixed primes `{3,7,12,23}` injects net cross-entropy penalty proportional to `KL` mass stolen on non-matching bytes), OR
     - an explicit **T1/T2 `FALSE_BEDROCK_SUSPECT`** boundary specifying the exact minimal mathematical repair (e.g., learned per-head gate, exact match vs cosine, variable lag induction, or why `enuminous/Moth`'s trailing-lag features belong in a gated residual/value channel or multi-lag bank rather than a fixed `+4 r^4` attention logit spike!).

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/enuminous_model_pilot/SOP27_WHY_PEEL_LPI420_B_V1_1.md` starting with:
- `# SOP-27 WHY-PEEL: LPI-420 BLUEPRINT B v1.1`
- Explicit T4 tag (`TRUE_BEDROCK_CERTIFIED` or `FALSE_BEDROCK_SUSPECT` with exact layer)
- Complete 3×4 counterfactual swap table across all 3 studies
- Complete decomposition tables (hit vs non-hit, `t<24` vs `t>=24`, high-bias vs low-bias, exact `r_{t,ℓ}` vs `r_{t-1,ℓ}` next-byte precision)
- Exact explanation of WHY Stale `(0,1)` beat Plain `(0,0)` on C4 en and GSM8K!
- Concise actionable lesson for `enuminous` model-level design (informing Blueprints A, C, and any potential B2 follow-up).
