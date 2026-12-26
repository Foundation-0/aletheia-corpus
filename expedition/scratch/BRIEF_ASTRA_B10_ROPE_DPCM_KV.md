# Astra Build 10 (`PRODUCTION_SYSTEM`): Adaptive Per-Head Block-Anchored `RoPE-DPCM` 2/3/4-Bit KV-Cache Compression Engine vs KIVI & Hadamard-RTN

VALUE_GATE_CATEGORY: PRODUCTION_SYSTEM
TANGIBLE_DELIVERABLE: One condensed PR on Moissanite-Labs/pc-wsc (feat/rope-dpcm-kv-cache) implementing a portable C11 + PyTorch block-anchored adaptive per-head RoPE-compensated closed-loop DPCM KV-cache compressor (2/3/4-bit) with k_bias subtraction and attention-sink isolation, benchmarked head-to-head against per-token RTN, KIVI-style per-channel/per-token asymmetric quantization, and Walsh-Hadamard RTN on both synthetic multi-regime streams and real trained small-transformer KV caches.
WHY_FRONTIER_ULTRA: Translating 1950s closed-loop predictive coding across rotary positional embeddings into a block-anchored O(1)-seekable C11 KV-cache codec — measuring actual per-head pre-RoPE temporal correlation on trained transformer attention layers, isolating static k_bias and attention sinks, comparing against KIVI and Hadamard-RTN on full attention-output distortion, and characterizing exact correlation-floor and throughput obstructions — requires deep transformer internals, signal-processing rate-distortion theory, and low-level C11 systems engineering.
ANTI_ROTE_CONFIRMATION: Zero textbook Lean certificates, zero standalone -certs repos, zero duplicate PRs; turns a verified +9.9 dB historical predictive-coding win directly into a benchmarked, C11-accelerated ML inference KV-cache codec with strict matched-bit controls and honest win-or-obstruction reporting.

## Context & Hard Resource / Hygiene Rules
- **Target Repo & Clean Worktree:** `[REDACTED_SECRET:unix_home_path]/Projects/pc-wsc-rope-dpcm` on fresh branch `feat/rope-dpcm-kv-cache` off `origin/main` (`Moissanite-Labs/pc-wsc`). Do NOT touch `[REDACTED_SECRET:unix_home_path]/Projects/pc-wsc`.
- **Host Constraints:** CPU-only (`CUDA_VISIBLE_DEVICES=""` — local RTX GPU has Xid 119, NEVER invoke CUDA!), peak RAM strictly `< 1.5 GiB` (NEVER download or load multi-GB LLMs! Use a fast, deterministic, locally-trained compact RoPE Transformer on CPU, e.g., 4-layer / 4-head / d=128 trained briefly on synthetic/byte text in `< 20s`, PLUS realistic multi-regime KV benchmarks with sinks, topic switches, and `k_bias`!). Use `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B`, portable C11 (`-O3 -Wall -Wextra -Werror`, ASan/UBSan clean).
- **Hygiene:** Zero `__pycache__` committed, `WEIGHTS=0`, zero `/home/<user>` paths, zero secrets, zero internal workflow IDs (`LPI-*`/`SOP-*`/`S220`/`W2-3`/`Track S*`), natural prose on PR/README/code.
- **Inspect Existing Code First:** Inspect `README.md`, `pyproject.toml`, source dirs, and `tests/` in `[REDACTED_SECRET:unix_home_path]/Projects/pc-wsc-rope-dpcm` so the new KV-cache codec integrates cleanly with existing `pc-wsc` structure and CI.

## Core Scientific & Engineering Deliverables
1. **Block-Anchored Adaptive Per-Head `RoPE-DPCM` Codec (Python + Portable C11 Kernel):**
   - Previous benchmark showed closed-loop RoPE-compensated DPCM gains `+9.5 to +10.1 dB` over RTN & Hadamard-RTN at `2/3/4` bits when $\rho = 0.95$ (crossing `+3 dB` at $\rho^* = 0.72$), whereas open-loop DPCM blows up (`-11.2 dB`) and naive DPCM without RoPE un-rotation fails!
   - Engineer a practical, production-structured KV-cache codec solving real inference constraints:
     - **RoPE Phase Compensation + Static `k_bias` Removal:** Undo deterministic RoPE step $R_{-\Delta t}$ (and optionally subtract static rotated key bias $R_t b_k$, since $R_t(W_k h_t + b_k) = R_t(W_k h_t) + R_t(b_k)$!) before forming the closed-loop prediction residual.
     - **Block-Anchored Random Access (`B in {16, 32, 64}`):** Anchor token `0` of every block (plus attention sink token `0` of the sequence) at higher precision (e.g. FP16/Q8_0) so decoding any block is **O(1)-seekable and block-parallel** with zero unbounded error propagation across topic switches! Account honestly for the exact **effective bits-per-element (including all anchors, scales, and predictor coefficients!)**.
     - **Adaptive Per-Head Predictor (`alpha_h`):** Estimate lag-1 pre-RoPE correlation per head/channel (`alpha_h = clamp(rho_h, 0, 0.98)`), automatically falling back to `alpha_h = 0` (exact RTN) on white/uncorrelated heads so the codec **NEVER degrades below RTN** on low-correlation heads!
     - **Portable C11 Fast Pack + Decode + Fused Attention-Score Kernel:** Compile with `-O3 -Wall -Wextra -Werror` and ASan/UBSan clean; verify bit-exact / `< 1e-6` Python-vs-C11 parity and measure real single-thread `Mparams/s` and `MB/s` pack/decode throughput!

2. **Head-to-Head Matched-Effective-Bit Benchmark (4 Codecs × 3 Regimes):**
   Compare at **strictly matched effective bits-per-element** (including anchor/scale metadata overhead! Test `~2.5`, `~3.25`, `~4.25` effective bpe):
   - **Baseline 1:** Per-Token Asymmetric RTN Quantization,
   - **Baseline 2:** **KIVI-style** Per-Channel Keys + Per-Token Values Asymmetric Quantization (strongest standard KV-cache baseline!),
   - **Baseline 3:** **Walsh-Hadamard Rotated RTN** (QuaRot / SpinQuant style),
   - **Proposed:** **Block-Anchored Adaptive Per-Head `RoPE-DPCM`** (with and without `k_bias` removal!).
   Evaluate across **THREE distinct regimes**:
   - **Regime 1 — Multi-Regime Synthetic Attention Suite (Smooth + Topic Switches + Attention Sinks + Static `k_bias`):** Measure key/value SNR (dB), attention-logit max/RMS error, softmax KL divergence, and final **attention-output relative L2 error** (`||Attn(Q, K, V) - Attn(Q, K_hat, V_hat)|| / ||Attn||`).
   - **Regime 2 — Real Trained Compact RoPE Transformer KV Cache (CPU-Trained End-to-End!):** Train a compact deterministic RoPE Transformer (e.g. 4 layers, 4 heads, `d_head = 32`, `seq = 256–512`, CPU `< 20s`) on real structured text (e.g., repo source/markdown text — zero external downloads!) AND **empirically measure the ACTUAL per-layer, per-head pre-RoPE lag-1 correlation $\rho_h$** on held-out sequences! Measure actual attention-output error and next-token logit KL/perplexity delta across all 4 codecs!
   - **Regime 3 — Adversarial White-Noise / Uncorrelated Control:** Verify adaptive `alpha_h -> 0` ties RTN cleanly (zero regression!).

3. **Falsifiable Kill-Gates & Honest Win-vs-Obstruction Reporting:**
   - **Gate 1 (Real Attention-Output Win):** On correlated/mixed heads (`rho >= 0.75`) and/or real trained Transformer KV caches, quantify exact attention-output L2 / logit-KL reduction vs **KIVI** and **Hadamard-RTN** at equal effective bpe — honestly reporting **`WIN`** ONLY where adaptive `RoPE-DPCM` beats BOTH KIVI and Hadamard-RTN cleanly, and **`OBSTRUCTION`** wherever KIVI per-channel scaling or low real-head correlation $\rho_h < 0.72$ wins!
   - **Gate 2 (C11 Throughput Overhead):** Report exact C11 pack and decode `Mparams/s` vs RTN and KIVI (honestly exposing serial intra-block dependency cost vs parallel block-level decode!).
   - **Gate 3 (Verification):** 3-mode isolated pytest (`-I -B`, `-I -O -B`, `-I -B -W error`, zero bare `assert`s in library code), C11 `-Wall -Wextra -Werror` + ASan/UBSan PASS, `$HOME/.local/bin/aletheia audit-check --safety-scan .` PASS (`0` secrets, `0` host paths, `WEIGHTS=0`).

## Shipping & Deliverable
- Commit cleanly on `feat/rope-dpcm-kv-cache`, push to `origin`, and open **ONE condensed PR** on `Moissanite-Labs/pc-wsc`, verifying GitHub CI checks pass!
- Write a crisp `<=30L` receipt to `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/FINDINGS_ASTRA_B10_ROPE_DPCM_KV_DEC12.md` with: PR URL + commit SHA + CI status, complete matched-effective-bpe table across RTN / KIVI / Hadamard-RTN / Adaptive `RoPE-DPCM` (both synthetic attention + REAL trained Transformer measured per-head $\rho_h$ distribution & perplexity/KL delta!), C11 throughput table, honest WIN vs OBSTRUCTION verdicts, and 3-mode + ASan/UBSan + `audit-check` receipts.
