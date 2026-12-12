# Astra Build 17 (`PRODUCTION_SYSTEM`): `Moissanite-Labs/pc-wsc#12` — Real Pretrained 30-Layer `SmolLM2-135M` KV-Cache Falsification (`RoPE-DPCM` vs `k_bias`-`KIVI` vs `Hadamard` vs Per-Head Hybrid)

VALUE_GATE_CATEGORY: PRODUCTION_SYSTEM
TANGIBLE_DELIVERABLE: In-place upgrade of Moissanite-Labs/pc-wsc PR #12 (feat/rope-dpcm-kv-cache) evaluating Adaptive RoPE-DPCM, KIVI, Hadamard-RTN, k_bias-subtracted KIVI, and a Per-Head Adaptive Hybrid (RoPE-DPCM + KIVI selector) end-to-end on the REAL pretrained 30-layer Transformer HuggingFaceTB/SmolLM2-135M (90 GQA KV heads, held-out long-context evaluation at matched 2/3/4-bit sealed bpe): decomposing raw adjacent pre-RoPE cosine (0.8672 median) into static k_bias drift vs true centered temporal Pearson correlation rho_h, measuring full-model held-out ΔPPL, next-token KL vs FP32, and layerwise attention L2 error across all codecs, and verifying exact per-head routing gains or obstructions honestly.
WHY_FRONTIER_ULTRA: Build 10 showed RoPE-DPCM beats KIVI by 32-66% when pre-RoPE adjacent correlation rho >= 0.72 but lost by 4-6% on a 96-step byte LM whose median rho was -0.0207; our real SmolLM2-135M diagnostic just measured 81/90 KV heads having raw adjacent cosine >= 0.72 (median 0.8672, max 0.9550). Resolving whether real pretrained subword LLMs gain massively from RoPE-DPCM, whether that 0.8672 correlation collapses once static k_bias is subtracted, and whether a per-head RoPE-DPCM/KIVI hybrid strictly dominates pure KIVI on real end-to-end Transformer perplexity requires exact RoPE phase un-rotation, matched-bpe sealed accounting, and full-model causal KV injection within 1.5 GiB CPU RAM.
ANTI_ROTE_CONFIRMATION: Zero Lean theorem recodification, zero standalone certificate repos, zero duplicate PRs (updates open PR #12 in place); directly falsifies or proves adaptive RoPE-DPCM and k_bias-subtracted KV compression on a real 30-layer pretrained subword LLM with exact matched-bpe end-to-end perplexity and KL metrics.

## Context & Hard Resource / Hygiene Rules
- **Target Repo & Clean Worktree:** `[REDACTED_SECRET:unix_home_path]/Projects/pc-wsc-rope-dpcm` on existing open PR branch `feat/rope-dpcm-kv-cache` ([Moissanite-Labs/pc-wsc#12](https://github.com/Moissanite-Labs/pc-wsc/pull/12)). Update PR #12 IN PLACE — do NOT open a new PR!
- **Hardware & Memory:** CPU-only (`CUDA_VISIBLE_DEVICES=""` — local RTX 3080 has Xid 119, NEVER touch CUDA!), `PYTHONDONTWRITEBYTECODE=1`, `OPENBLAS_NUM_THREADS=1`, `OMP_NUM_THREADS=2`, peak RAM strictly `< 1.5 GiB`! Use `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (`torch 2.15`, `transformers 5.24`, `safetensors 0.8`, `huggingface_hub 2.4`).
- **Zero Weights in Git (`WEIGHTS=0`):** Store downloaded `HuggingFaceTB/SmolLM2-135M` checkpoint strictly in `/tmp/pcwsc_b17_work/` (isolated from any other build's temp dir — NEVER touch `/tmp/transverse_b15_work/`!). Clean up `/tmp/pcwsc_b17_work/` after verification. NEVER commit model weights or compiled `.so` binaries!
- **Hygiene:** Zero `__pycache__` committed, zero `/home/<user>` paths, zero secrets, zero bare `assert`s in production code (`-O` safe), zero internal workflow IDs, natural technical prose in PR/docs/comments.
- **Inspect Existing PR #12 First:** Read `studies/rope_dpcm/` and `tests/` in `[REDACTED_SECRET:unix_home_path]/Projects/pc-wsc-rope-dpcm` so all new real-LLM KV compression codecs, sealed bpe accounting, and C11 hooks compose seamlessly with existing PR #12 code and CI!

## Core Scientific & Engineering Questions to Answer Rigorously

### 1. The `0.8672` Pre-RoPE Mystery: Raw Cosine vs Centered Pearson $\rho_h$ Decomposition on Real `SmolLM2-135M`
Download Apache-2.0 `HuggingFaceTB/SmolLM2-135M` (`30` layers, `9` query heads, `3` GQA KV heads = `90` KV heads, `head_dim = 64`) into `/tmp/pcwsc_b17_work/`. Over held-out English prose (`>= 1,024` tokens, e.g., deterministic public-domain text or multiple `512`-token blocks):
- Extract **exact pre-RoPE keys** $K_{\text{pre}}^{(\ell, h)} \in \mathbb{R}^{T \times 64}$ (BEFORE rotary embedding $R_t$ is applied!) AND **post-RoPE keys** $K_{\text{post}}^{(\ell, h)}$ AND **values** $V^{(\ell, h)}$ across all `90` KV heads.
- Measure and report per-layer & global distribution (`min / p25 / median / p75 / p90 / max` and fraction `>= 0.72`) of **THREE DISTINCT METRICS**:
  1. **Raw adjacent-token pre-RoPE cosine** $\cos(k_t, k_{t-1})$ (reproducing the `~0.867` measurement).
  2. **Centered (mean/$k_{\text{bias}}$-subtracted) adjacent-token pre-RoPE correlation** $\rho_h^{\text{centered}} = \operatorname{corr}(k_t - \bar{k}_h, k_{t-1} - \bar{k}_h)$ (separating static channel bias from genuine temporal smoothness!).
  3. **Lag-1 optimal AR(1) predictability $R_h^2$** of $k_t - \bar{k}_h$ from $k_{t-1} - \bar{k}_h$ (scalar $\alpha_h$ AND per-channel $\alpha_{h,c}$!).
- **Immediate Scientific Clarity:** This single decomposition immediately reveals whether `SmolLM2-135M`'s `0.867` cosine is (A) mostly a giant static `k_bias` channel offset (which `k_bias`-centered `KIVI` or `RTN` kills at `~0` bits!) OR (B) genuine residual temporal autocorrelation where `RoPE-DPCM` crushes `KIVI` — OR (C) a **heterogeneous head spectrum** where some layers/heads have high centered $\rho_h$ and others have near-zero centered $\rho_h$!

### 2. Full-Model Real-LLM KV-Cache Compression Benchmark (`SmolLM2-135M`, Exact Matched Sealed BPE!)
Implement clean, exact **full-model causal KV-cache quantization injection** for `SmolLM2-135M` (compressing **all past blocks** of `64` tokens across ALL `30` layers, preserving exact attention-sink handling / unquantized current window consistently across ALL arms, and strictly matching **exact sealed bits-per-element** `2.3672 / 3.3516 / 4.3359 bpe` — including every anchor, scale, zero-point, mean/bias vector, and routing bit!):
Evaluate **6 controlled arms** on held-out `SmolLM2-135M` sequences (`>= 512–1,024` tokens × multiple evaluation prompts, scoring `>= 1,024` next-token predictions against exact FP32 unquantized KV cache):
1. **Arm 0:** `FP32` unquantized KV reference (exact baseline PPL).
2. **Arm 1:** `RTN` (per-token group quant, matched sealed bpe).
3. **Arm 2:** `KIVI` (per-channel keys across the 64-token block, per-token values — standard SOTA baseline!).
4. **Arm 3:** `Hadamard-RTN` (orthogonal Walsh-Hadamard transform before RTN — strong rotation baseline!).
5. **Arm 4:** **`k_bias`-Centered `KIVI` (and `k_bias`-Centered `Hadamard`)** — explicitly testing whether subtracting the per-head static key mean $\bar{k}_h$ (exact linear-RoPE commutativity $R_t(k_t) = R_t(k_t - \bar{k}_h) + R_t(\bar{k}_h)$!) gives a **free accuracy boost over stock `KIVI`** at matched sealed bpe!
6. **Arm 5:** **`Adaptive RoPE-DPCM` (retaining bias & removing bias)** — using the exact PR #12 C11/Python block-anchored closed-loop codec!
7. **Arm 6 (Per-Head Heterogeneous Braid):** **`Adaptive Per-Head Hybrid (RoPE-DPCM + KIVI)`** — selects per block/head between `RoPE-DPCM` and `k_bias`-`KIVI` (charging `1` selector bit per block in sealed bpe!) based on calibrated residual energy / $\rho_h$!

Also test **Key-Only Quantization** (keeping Values FP32 to isolate the exact RoPE-key phenomenon cleanly!) AND **Joint Key+Value Quantization** (full KV cache at 2/3/4-bit!).

### 3. Exact Metrics & Honest Aletheia Kill Gates (Laws 3 & 4)
Report exact tables at `2 / 3 / 4`-bit matched sealed bpe:
- **End-to-End Full-Model Held-Out PPL** and **$\Delta\text{PPL}$ vs FP32**
- **Exact Next-Token KL Divergence vs FP32 (nats / µnats)** and **Top-1 Token Agreement (%) vs FP32**
- **Mean Layerwise Attention Output Relative L2 Error** (plus breakdown by early / middle / late layers!)
- **Exact Per-Head Hybrid Routing Breakdown:** What fraction of the `90` heads × blocks actually chose `RoPE-DPCM` vs `k_bias`-`KIVI`?
- **Honest Verdict Rule:**
  - If `RoPE-DPCM` beats `KIVI` on real `SmolLM2-135M`, report `WIN` with exact $\Delta\text{KL}$ and $\Delta\text{PPL}$!
  - If centered $\rho_h^{\text{centered}}$ collapses once `k_bias` is removed so **`k_bias`-Centered `KIVI` / `Hadamard`** beats `RoPE-DPCM` (proving the `0.867` raw cosine was a static `k_bias` mirage!), report THAT honestly as an **extraordinary scientific diagnosis**: **`RoPE-DPCM` OBSTRUCTION on centered subword keys + `k_bias`-`KIVI` / `Hadamard` WIN (or tie)**!
  - Either way, the truth on a REAL 30-layer pretrained subword Transformer is 100% resolved with zero speculation!

## Verification, Documentation & Shipping Checklist
1. Save reproducible real-LLM evaluation script & compact JSON/markdown results inside `studies/rope_dpcm/` (zero weights, zero binaries!). Ensure CI unit tests remain fast (`< 30s`, deterministic, zero network download required in CI!).
2. Run ALL existing + new tests across ALL 3 isolated Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`), plus C11 `-O3 -Wall -Wextra -Werror` and ASan/UBSan.
3. Run `aletheia audit-check --safety-scan .` (confirm `0` secrets, `0` host paths, `0` bare assertions, `0` bytecode caches, `WEIGHTS=0`).
4. Clean up `/tmp/pcwsc_b17_work/`.
5. Push cleanly to `origin/feat/rope-dpcm-kv-cache` (updating **PR #12** in place), post a concise natural technical update comment on PR #12 with the real `SmolLM2-135M` raw-vs-centered $\rho_h$ decomposition and full-model PPL/KL table, and verify **GitHub CI checks PASS**!
6. Write a concise `<= 30`-line verification receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B17_PCWSC_REAL_LLM_KV_DEC12.md` with PR #12 URL, new commit SHA, CI status URL, raw-vs-centered 90-head $\rho_h$ stats, full-model `SmolLM2-135M` PPL/KL/Top-1/L2 table across all arms at 2/3/4-bit, hybrid routing %, peak RSS, and verification pass summary.
