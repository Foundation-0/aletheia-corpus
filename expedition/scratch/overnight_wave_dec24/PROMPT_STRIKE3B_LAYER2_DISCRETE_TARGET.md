# Frontier Strike 3B (SOP-25 Inversion GPU Strike — H4-CLEAN, ZERO CLAUDE!): Cracking Discrete Tokenization Beyond Layer 1 (Factored Super-Symbol Head & Entropy-Spike Causal Boundaries)

Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike3b_layer2_inversion`.
Apply The Aletheia Method (Laws 1-5, SOP-20/25/27). Strictly ZERO Claude (`H4`).

## Context — The Stunning Strike 3 SOP-25 Surprise (READ FIRST!)
Read `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike3_gpu_rechunk_rl/SUMMARY_STRIKE3.md` and `SOP27_WHY_PEEL_STRIKE3_GPU.md` (and inspect `exp_layer2_rechunking.py` to reuse the exact CPython + Grammar splits and FLOPs accounting!).

In Strike 3 (`KG-ML-1`), on real CPython code at strictly matched `171,136` params & `2.138T` dense FLOPs:
- `flat` bytes: `3.2470 BPB`
- `Layer 1` discrete tokenization: `2.7325 BPB` (**-0.5145 BPB huge gain!**)
- `Layer 2` (MI-aligned hidden-state pooling): `2.6867 BPB` (**-0.0459 BPB over L1**)
- **SURPRISE (`SOP-25`):** `reversed` null beat MI-aligned Layer-2 by **`0.0102 BPB`** (`2.6765 BPB`!), AND won on Grammar too (`0.9882` vs `0.9915`)!

## SOP-25 Hypothesis to Test Live on RTX 3080 (Falsifiable!)
Why did Layer-1 tokenization crush flat bytes (`-0.5145 BPB`) while Layer-2 MI-aligned hidden pooling lost to its reversed null?
**Hypothesis (Two Mechanisms):**
1. **Causal Boundary Direction (`Entropy-Spike vs MI-Merge`):** In causal autoregressive prediction, merging a high-MI pair `(a, b)` hides the surprising token `a` inside a delayed chunk until `b` arrives, whereas cutting **immediately AFTER high-entropy/surprising tokens** (entropy-spike causal boundaries — which reverses high-MI boundaries!) exposes surprising context immediately to upper layers!
2. **Discrete Output Alphabet Shortening (`Factored Super-Symbol Target Head`):** Layer-1 tokenization works not merely by pooling inputs, but by changing the **OUTPUT PREDICTION TARGET** into a higher-order discrete symbol (predicting whole chunks in one softmax step, cutting autoregressive credit depth!). A Layer-2 hidden pooler with a Layer-1 token head NEVER changes the target alphabet! By contrast, **Hierarchical Factored Discrete Prediction**:
   $$P(x_{1:T}) = \prod_{j} P(Z_j \mid Z_{<j}, \text{ctx}) \cdot P(\text{sub-tokens of chunk } j \mid Z_j, \text{local ctx})$$
   where $Z_j$ is a **Layer-2 discrete super-symbol** (learned via Level-2 BPE / hierarchical MDL grammar over Layer-1 tokens OR DVQ discrete latent codebook supervised by next-super-symbol cross-entropy!) genuinely extends discrete tokenization BEYOND Layer 1!

## Exact Controlled RTX 3080 GPU Experiment (Matched FLOPs & Parameters!)
Wrap GPU run via `host_resource_guard.py --exec --min-mem-gib 10 --require-gpu-idle --timeout-seconds 720 -- $HOME/.venvs/aletheia-gpu/bin/python3 -I -B <script.py>` (`PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, real NVML power/energy, peak VRAM `< 6 GiB`, exit allocated CUDA bytes == 0!).

Reuse the exact Grammar + CPython datasets from Strike 3 (at matched dense FLOPs and matched param budget, 5 seeds each!) and compare FIVE arms:
1. **`L1_baseline`:** Layer-1 discrete tokenization baseline (reproduces Strike 3 `2.73 BPB`).
2. **`L2_mi_pool`:** Strike 3 MI-aligned hidden pooling (reproduces baseline L2).
3. **`L2_entropy_spike` (NEW — Causal Boundary Inversion!):** Cuts placed strictly after high-conditional-entropy (surprise) tokens vs matched reversed/shifted null!
4. **`L2_factored_supersymbol` (NEW — Hierarchical Discrete Target Alphabet!):** Predicts discrete Layer-2 super-symbols $Z_j$ (constructed by Level-2 MI/BPE merging of Layer-1 tokens, causal strictly!) via a dedicated upper Transformer over super-symbols + lightweight exact local decoder $P(\text{tokens} \mid Z_j)$ (computing exact, lossless total **BPB = total nats / (bytes * ln 2)** with zero cheating — verify lossless probability normalization $\sum P = 1$!).
5. **`L2_supersymbol_misaligned_null` (MATCHED NULL!):** Identical factored super-symbol architecture & FLOPs, EXCEPT Level-2 super-symbols are formed from **misaligned / random / shifted** Layer-1 merges!

## Pre-Registered Kill Gates (Brutal Honesty!)
- **Lossless Normalization Audit (Mandatory):** Exact numerical check that factored decoding probabilities sum to `1.0` (exact lossless BPB, zero double-counting or leakage of future chunk boundaries!).
- **Gate 1 (Entropy-Spike vs MI-Merge):** Does `L2_entropy_spike` flip the sign and beat `L2_mi_pool` AND its own reversed null by `>= 0.01 BPB`?
- **Gate 2 (Factored Discrete Super-Symbol Beyond Layer 1):** Does `L2_factored_supersymbol` beat BOTH `L1_baseline` (`>= 0.02 BPB`) AND `L2_supersymbol_misaligned_null` (`>= 0.01 BPB`) on held-out Grammar and/or CPython across 5 seeds at matched FLOPs?
- If BOTH fail, report `FALSIFIED` honestly and peel the exact information-theoretic obstruction (`SOP-27`)!

## Deliverables (in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/overnight_wave_dec24/strike3b_layer2_inversion/`)
1. `exp_layer2_inversion.py` (clean, reproducible, zero bare `assert`s, lossless BPB check, NVML telemetry).
2. `STAGE1_VERDICT_3B.json` (exact multi-seed BPB tables, matched FLOPs/params, NVML power/energy, kill-gate verdicts).
3. `SOP27_WHY_PEEL_STRIKE3B.md` (Dual-Layer `LPI-306`: plain-English explanation of what actually makes discrete chunking work beyond Layer 1 + T1-T4 bedrock).
4. `SUMMARY_STRIKE3B.md` (STRICTLY <=25 lines with exact numbers, verdicts, PR readiness for `Moissanite-Labs/silitok` or `Moissanite-Labs/quant`, and SHA-256s).
