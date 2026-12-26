# Strike ML-5b Brief ($0 CPU) — Exact Full-Architecture Gauge Audit on Dory 2.0 4B (Mamba-2 + Attn + MLP + Embed/LM-Head) & Inkling-2-Mini KH+QC Check

**STRICT H4 / ZERO LOCAL GPU / ZERO CLOUD SPEND:** Zero Claude usage. Always run with `CUDA_VISIBLE_DEVICES="" HF_HUB_OFFLINE=1` and `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3`. Do NOT touch local CUDA or `chabi/`. Working directory: `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/lpi357_ml_stage1/strike_ml5b_dory_full_arch/`.

## Breakthrough Context (from ML-5 `52042d40c075`)
In Strike ML-5 on full real layers of `Dory 2.0 4B` (`L1 MLP + L5 Attention`, native width `3072 = 1024 × 3`), we discovered a striking nonlinear braid synergy:
- QuaRot Kronecker-Hadamard (`KH`) alone cut W4 MSE by only **-5.4%** (`2.724e-6 -> 2.577e-6`).
- Pure Data-Free Quartic-Cayley (`QC-5`) alone cut W4 MSE by only **-2.1%** (`2.724e-6 -> 2.667e-6`).
- **Hybrid `KH + QC-5 (+V)`** slashed W3/W4 full-layer MSE by **-43.96% / -44.52%** (`2.724e-6 -> 1.511e-6`), beating BOTH Block-64 FWHT and `KH` by `>= 5%` on MSE and block L2 in **5/5 seeds** at both W3 and W4, with `0.0001653` BF16 storage invariance error, in `14.8s` on CPU, 100% data-free and `$0` runtime cost!
- Meanwhile, `Gemma-4-E2B` failed `$0`-cost offline invariance because of learned post-RMSNorm diagonal gains (`45/1536` matching gain triples).

## Exact Questions & Preregistered Gates (Locked Before Coding — Strict Law 3/4, 5 Seeds `101..505`)

### Gate KG-ML5B-1 — Exact `$0`-Cost Full-Architecture Gauge Invariance Through Dory 2.0 4B's Recurrent (Mamba-2) + Attention + MLP + Embed/LM-Head Path
1. Inspect `Dory 2.0 4B` `config.json`, model architecture (`hybrid_override_pattern` / layer types), and every tensor name/norm in its cached safetensors.
2. Verify mathematically AND numerically (in FP64 AND after BF16 storage round-trip!) whether **ONE SINGLE shared orthogonal residual-stream matrix $Q_R \in O(3072)$** commutes with zero runtime cost through **EVERY** component of `Dory 2.0 4B`:
   - `embed_tokens` (`E -> E Q_R^T`)
   - Every **Mamba-2 / recurrent layer** (`norm -> in_proj` absorbed as `W_in diag(gamma) Q_R^T`, internal `conv1d/SSM/gate/rmsnorm` UNTOUCHED, `out_proj` absorbed as `Q_R W_out` — verify whether ANY post-norm or residual scale blocks commutation!)
   - Every **Attention layer** (with optional per-KV-head bilateral `Q_V` on `V -> O`!)
   - Every **MLP layer** (`norm -> up_proj` and `down_proj`)
   - Final `norm_f` + `lm_head` (`W_head diag(gamma_f) Q_R^T` — check if weights are tied with `embed_tokens`! If tied, folding `gamma_f` into `lm_head` breaks tying unless `gamma_f` stays online — report exact tying status and exact invariance honestly!).
3. Run an exact multi-layer end-to-end forward pass through a real contiguous prefix of `Dory 2.0 4B` layers (covering **embed + Mamba-2 + MLP + Attention**, e.g. layers `0..5` or first block of each type in exact model forward order!) comparing **unquantized original** vs **unquantized $Q_R$-transformed (FP64 and BF16 stored)** outputs on held-out sequences (`seq_len=16`).
- **PASS criterion:** (a) Zero blocking post-RMSNorm gains on Dory's residual path (exact algebraic commutation across Mamba-2 + MLP + Attention), (b) FP64 end-to-end multi-layer prefix invariance relative L2 error `<= 1e-12`, and (c) BF16-stored unquantized invariance relative L2 error `<= 5e-3` (and comparable to unmodified BF16 baseline).

### Gate KG-ML5B-2 — Full-Model Multi-Layer `KH + QC-5 (+V)` Quantization Gain Across Mamba-2 + MLP + Attention (W3 & W4, `$0` Runtime Cost)
1. Fit ONE shared data-free `KH + QC-5` residual rotation $Q_R \in O(3072)$ across real Mamba-2 (`in_proj`, `out_proj`), MLP (`up_proj`, `down_proj`), and Attention (`q/k/v/o_proj`) layers of `Dory 2.0 4B` (reuse/adapt the fast vectorized C++/NumPy engine from `strike_ml5_full_layer_cayley/` so total R4 runtime stays `< 150 s`/mode!).
   - Also check whether **WHY `KH + QC-5` exploded from `-5.4%` to `-44.5%`** holds on **Mamba-2 `in_proj`/`out_proj`** too (and measure what fraction of the `-44.5%` gain comes from `QC-5` removing outlier channels left by `KH` vs shrinking specific projections!).
2. Compare Identity RTN vs Block-64 FWHT vs QuaRot Kronecker-Hadamard (`KH`) vs `KH + QC-5` vs `KH + QC-5 + V` at W3 and W4 (symmetric per-group-64, FP16 scales, 5 seeds `101..505`) on BOTH:
   - Pooled full-layer weight MSE across Mamba-2 + MLP + Attention, AND
   - **Multi-layer sequential forward-pass L2 drift** across real contiguous layers (Mamba-2 -> MLP -> Attention!) on held-out token embeddings (plus heavy-tailed $t_4$ probes and column-scrambled null!).
3. **Cross-Architecture Bonus Check (Inkling-2-Mini `2304 = 256 × 9`):** Run a fast check on `Inkling-2-Mini` (`L0` gate/attention/MLP norm structure) to verify (a) whether Inkling's residual path is `$0`-cost gauge-invariant (or has Gemma-style post-norms), and (b) whether `KH + QC-5` reproduces the nonlinear jump on `2304` (`H_256 ⊗ O_9`) vs `KH` alone!
- **PASS criterion:** On `Dory 2.0 4B` multi-layer sequential forward pass (including real Mamba-2!), `KH + QC-5 (+V)` beats BOTH Identity RTN (`>= 20%` MSE, `>= 10%` multi-layer forward L2) AND QuaRot `KH` (`>= 10%` relative MSE reduction AND `>= 5%` relative multi-layer forward L2 reduction) in `>= 4/5` seeds at W4 (and report W3 honestly!), with BF16 round-trip verified and total offline full-model (all layers) CPU conversion time estimated!

## Deliverables & R4 Verification
1. Write `run_strike_ml5b.py` + `verify_r4.py` (zero bare `assert`s, deterministic seeds, CPU-only, RSS `< 6 GiB`, wall time `< 180 s`/mode).
2. Execute full R4 3-mode verification (`-I -B`, `-I -O -B`, `-I -B -W error`) producing byte-identical `results_ml5b.json` and stdout, zero stderr/warnings, saving `r4.json`.
3. Remove any temporary scratch files and write concise `FINDINGS.md` (`<= 30L`) with exact verdicts, multi-layer Mamba+MLP+Attn table, Inkling-2-Mini residual-gauge check, `SOP-25` diagnosis of WHY `KH + QC-5` beats `KH` by `~40%` MSE, SHA-256 hashes, and concrete go/no-go for packaging `Moissanite-Labs/quant` PR + Stage-2 full-model Dory W4 GPU PPL test!
