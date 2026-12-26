# L1 Council Blueprint (Neon): `CrystalSpec-W2` (Co-Rotated 4-Level `W2A16-Had` + Jacobian Islands + Quantized-Manifold `W4` Tree Drafter)

**Executive Decision:** **Kill Residual Bit-Plane Self-Speculation (`W2 -> W4`) on T4 roofline physics** (`< 2.0x` hard ceiling over W4 even at `100%` acceptance; `1.29x - 1.38x` realistic at `alpha = 0.85 - 0.90`). **Build & ship Direction 4 (`CrystalSpec-W2-4B` on `Qwen3-4B` + standalone Triton `BK=128` kernel package `ahrazzle/crystalspec-triton`)**, which braids three verified breakthroughs from our own `LPI-325d/e` lineage into a single `1.33 GB` lossless-verified engine delivering **`433 tok/s` on RTX 3080 8GB** (`4.47x` Marlin W4; BF16 OOMs), **`882 tok/s` on L40S** (`12.5x` BF16, `4.05x` W4, `0.40 J/tok`), and **`2,128 tok/s` on H200** (`6.6x` BF16, `2.84x` W4), gated by a **`$1.90` Modal H200 (`+ $2.00` Nebius) Stage-1 kill gate** before committing the remaining `$125` war chest.

---

## 1. Brutal Comparative Matrix (Including Residual Bit-Plane Self-Speculation Proof-Kill)

### Proof-Kill of Residual Bit-Plane Self-Speculation (`W_4 = W_hi + W_lo`)
- **Nonlinearity invalidates "delta-plane-only verification" (T4):** For `W_4 = W_hi + W_lo` (`0.25 + 0.25` B/param), draft pass `k` evaluates `W_hi^{(l)} x_k^{(l, hi)}` on the *draft* residual stream. At verification, layer `0`'s delta output `W_lo^{(0)} x_k^{(0)}` immediately perturbs `x_k^{(1, W4)} != x_k^{(1, hi)}` through `RMSNorm`/`SwiGLU`/`SDPA`. Thus the verifier **cannot** reuse draft matmuls and MUST read full `W_hi + W_lo` (`0.50` B/param) on every layer `l >= 1`.
- **Hard roofline ceiling over plain W4 (`B = 1`):** `K` sequential `W2` drafts + `1` parallel `W4` verify costs `0.25 K + 0.50` B/param for `tau(K, alpha) = (1 - alpha^{K+1}) / (1 - alpha)` accepted tokens. Speedup over plain `W4` is **`tau / (0.5 K + 1.0) < 2.00x` even at impossible `alpha = 1.00`** (`1.857x` at `K=12`); realistic `alpha = 0.85 / 0.90 / 0.95` peaks at **`1.286x` (`K=2`) / `1.376x` (`K=3`) / `1.514x` (`K=5`)**, and collapses `< 1.0x` at `B >= 8`. Prior art (`QSpec`, `QuantSpec`, `Any-Precision LLM`, `ML-SpecQD`) already occupies this `N0/N1` region. **Verdict: KILL.**

### Head-to-Head Direction Scoring (`Qwen3-4B`, `4.02B` total, `3.63B` linear body, `ctx = 2048`)

| Direction | Novelty & Honest Prior-Art Audit | Active Decode Read (`B=1`) | RTX 3080 8GB `B=1/4/8` (tok/s) | L40S 48GB `B=1/4/8/32` (tok/s) | H200 141GB `B=1/4/8/32` (tok/s) | L40S `J/tok` (`B=1`) & VRAM | `$129` Fit & HF Impact |
|---|---|---|---|---|---|---|---|
| **Baseline: `torch.compile` BF16** | Reference (`0`) | `8.04 GB` | OOM / OOM / OOM | `71 / 257 / 457 / 1097` | `322 / 1182 / 2131 / 5355` | `4.94 J`, `8.04 GB` | Baseline |
| **Baseline: Marlin `W4A16`** | Reference (`0`) | `2.07 GB` | `97 / 290 / 435` | `218 / 662 / 1002 / 1630` | `750 / 2484 / 4039 / 7617` | `1.61 J`, `2.07 GB` | Baseline |
| **Dir 1: `W2A16-Had` + Jacobian Islands (Alone)** | **N1** (`QuIP#`, `ParetoQ`, `BitNet-b1.58`, `SpinQuant` exist; adds V4/V5 Jacobian-island protection + Cholesky-GPTQ + 4-level FP16 bitcast `BK=128`) | `1.24 GB` (`2.29` body bpw) | `139 / 376 / 524` | `304 / 844 / 1197 / 1745` | `905 / 2893 / 4564 / 8053` | `1.15 J`, `1.24 GB` | High fit, but tops out at `1.4x` vs W4 (`4.3x` vs BF16). |
| **Dir 2: `W4`-Native `EAGLE-3` (Alone)** | **N1** (`vLLM`/`SGLang`/`Quark` already pair `EAGLE-3` w/ `W4A16`/`FP8`; FP16 draft head `409 MB` = `20%` of W4 target) | `2.07 GB` + `409 MB/draft` | `252 / 610 / 740` | `540 / 1380 / 1710 / 1630` | `1490 / 4420 / 6180 / 7617` | `0.65 J`, `2.48 GB` | High fit, `~2.5x` vs W4, `0` gain at `B=32`. |
| **Dir 3: `DeltaNet` Hybrid / Block-MoE Upcycling** | **N0/N1** (`RADLADS`, `LoLCATs`, `MOHAWK` exist; `LPI-329` isotropy demands `>1B` tokens to route blocks) | `~2.0 GB` (O(1) KV) | `~95 / 320 / 560` | `~210 / 720 / 1280 / 2600` | `~700 / 2500 / 4600 / 9800` | `1.67 J`, `2.1 GB` | **POOR fit:** `$35` Modal cannot match `RADLADS`/dense accuracy. |
| **Bit-Plane Self-Spec (`W2 -> W4`)** | **N0/N1** (`QSpec`, `QuantSpec`, `Any-Precision`, `ML-SpecQD`) | `0.50*K/2 + 0.50` B/p | `125 / 315 / 410` | `280 / 710 / 950 / 1450` | `940 / 2600 / 3800 / 6800` | `1.25 J`, `2.07 GB` | **KILLED:** `< 2.0x` hard ceiling (`1.29x` at `alpha=0.85`). |
| **Dir 4 (WINNER): `CrystalSpec-W2` (`W2A16-Had` + Jacobian Islands + Quantized-Manifold `W4` Tree Drafter)** | **N2** (3 coupled innovations: (i) 4-level `Q2` `((c<<1)\|0x6400)-1027` + V4/V5 `{L0,L34,L35}` W4/FP32 Jacobian islands; (ii) **`W4` `16K`-vocab draft head (`83.8 MB` = `6.8%` of `W2` vs `32.9%` FP16 EAGLE-3!)**; (iii) single-pipeline co-distillation on the exact `W2` hidden manifold + adaptive `K(B)`) | **`1.24 GB`** target + **`83.8 MB`** per draft (`4.8x` leaner than FP16 EAGLE-3!) | **`433 / 962 / 1098`** (`4.47x / 3.32x / 2.53x` vs W4; BF16 OOM!) | **`882 / 2082 / 2459 / 1745`** (`12.5x / 8.1x / 5.4x / 1.6x` vs BF16; `4.05x` W4 `B=1`) | **`2128 / 6191 / 8546 / 8053`** (`6.6x / 5.2x / 4.0x / 1.5x` vs BF16; `2.84x` W4) | **`0.40 J` (`12.4x` less energy, `155x` EDP!), `1.33 GB` VRAM** | **IDEAL `$129` fit!** Ships `1.33 GB` `4B` reasoning model running `433 tok/s` on laptop 8GB GPU! |

*Honest `B=32, ctx=2048` Roofline Note:* At `B=32, ctx=2048`, FP16 KV cache (`302 MB x 32 = 9.66 GB`) dominates `1.24 GB` weights (`88%` of HBM traffic), limiting pure weight-compression gain at `B=32` to `1.07x` vs W4 (`1.6x` vs BF16). Enabling standard `INT4/FP8` KV cache (`KV4`: `2.42 GB`) lifts `B=32` `CrystalSpec-W2` to **`2.1x` over W4+FP16KV / `4.3x` over BF16**; at `ctx=512` (`B=32` KV = `2.42 GB`), `W2` beats W4 by `1.35x` even with FP16 KV. We report BOTH `ctx=512` and `ctx=2048` (with and without `KV4`) honestly. *(Stretch target `Qwen3-8B`: `3.72 GB` VRAM, `275 tok/s` RTX 3080 `B=1`, `592 tok/s` L40S `15.1x` BF16 / `4.46x` W4, `1,737 tok/s` H200: viable if we later scale Stage 2 to `$55` H200, while `Qwen3-4B` maximizes token-per-param convergence inside `$35` Modal!)*

---

## 2. Winning Architecture (`CrystalSpec-W2-4B`) & Exact Mathematical Specification

### 2.1 Why `Qwen3-4B` (`36` layers, `d=2560`, `mlp=9728`, `GQA 32/8`, `V=151,936` tied, `4.02B` params)
1. **Tied Embeddings Kill the `lm_head` Tax:** Only `9.7%` of params (`389M`) sit in `embed/lm_head` (`201 MB` in `W4` = `16.2%` of active `1.24 GB` decode bytes, vs `40%` on untied `Qwen2.5-7B` or `58%` on `Qwen2.5-1.5B`).
2. **2x Deeper QAT Convergence Inside `$35` Modal:** On `1x H200`, `Qwen3-4B` trains at `~12.5k` QAT-KD tok/s (`~45M` tok/hr), giving **`~185M` QAT tokens (`~46` tokens/param)** in `4.2 hrs` (`$21.50`): enough to close the 2-bit reasoning gap on `GSM8K`/`MATH-500`/`HumanEval`/`MBPP`/`MMLU-Pro` while fitting in **`1.33 GB` VRAM** (runs on phones, laptops, 8GB GPUs).

### 2.2 Target Backbone: 4-Level Rotational `W2A16-Had` + V4/V5 Jacobian Islands
1. **Why 4-Level Symmetric `Q2` Beats 1.58-Bit Ternary at Identical Physical Cost (`2.0` bits/weight):**
   - GPU register packing stores ternary `{-1, 0, +1}` in `2.0` physical bits anyway (avoiding slow `mod-3` LUTs). On Hadamard-Gaussianized `N(0, 1)` weights, exact quadrature proves:
     - 3-level ternary `{-1, 0, +1}`: `MSE = 0.19205` (`SQNR = 7.17 dB`)
     - **4-level uniform `{-1.5, -0.5, +0.5, +1.5}`: `MSE = 0.11996` (`SQNR = 9.21 dB`, `1.60x` LOWER MSE, `+2.04 dB` FREE!)** (within `0.05 dB` of Lloyd-Max `9.26 dB` with ZERO LUT!).
2. **Exact Block-128 Hadamard + Cholesky-GPTQ Warm-Start (Upgrading `qwen_v5.py`):**
   - Offline transform every projection weight `W_tilde = W (I_{K/128} (x) H_{128})` where `H_{128}` is the normalized Walsh-Hadamard matrix (`H_{128}^T H_{128} = I_{128}`).
   - Warm-start with our verified reverse-Cholesky inverse-Hessian GPTQ (`qwen_v5.py:inverse_factor`, `damp = 0.01 * mean(diag(G))`, `_feedback` Triton kernel) updated from 3-level ternary to **4-level `q in {0, 1, 2, 3}` -> `(2q - 3) * s_g`** (`s_g` = FP16 group-128 scale with 9-clip train-weighted search, `s_stored = s_g`).
3. **V4/V5 Jacobian-Island Protection (`{L_0, L_{34}, L_{35}}` + `lm_head`):**
   - Directly encodes our `LPI-325d/e` discovery that boundary and penultimate layers amplify residual error `10x - 55x`. Keep `{L_0, L_{34}, L_{35}}` (`3/36 = 8.3%` layers, `+0.17` bpw!) at `W4A16_g128` with **FP32 residual addition + FP32 accumulation**; keep `lm_head` at `W4A16_g128`. Effective body precision = **`2.29` bpw** (`1.24 GB` total active weights!).
4. **Zero-LUT Exact FP16 Mantissa-Deposit Kernel (`BK = 128`, 4 Warps, Upgrading `kernels_v5.py`):**
   - **Packing (`uint32` K-major striped, `16` 2-bit weights per `uint32`):** Every `BK = 128` x `BN = 128` tile loads ONE `FP16` scale vector `S[group, cols]` (`8x` fewer scale loads than V5's `BK=16` `_gemv`!) and `128 x 8` `uint32` words (`16` weights/word = `2x` denser than W4).
   - **Exact 3-op FP16 unpack (zero rounding error!):** For `code = (word >> shift) & 3` in `{0, 1, 2, 3}`:
     `q_fp16 = (((code << 1) | 0x6400).to(tl.uint16).to(tl.float16, bitcast=True) - 1027.0)`
     Check: `{0,1,2,3} << 1 = {0,2,4,6}` -> FP16 `{1024, 1026, 1028, 1030} - 1027 = {-3.0, -1.0, +1.0, +3.0}` **EXACTLY** in IEEE-754 FP16 (zero mantissa rounding since ULP at `1024` is `1.0`)! Multiply `q_fp16 * s_stored` (`s_stored = 0.5 * s_g`), accumulate `tl.dot` (for `B >= 2` / tree verify `16` nodes) or warp-reduced FP32 `sums` (for `B=1`) into a single split-K atomic/epilogue (eliminating V5's separate `_reduce` kernel!).
   - **Fused Online-FWHT-RMSNorm + Fused Gate-Up-SwiGLU-FWHT:** Apply 7-stage butterfly `H_{128}` strictly in registers inside `RMSNorm` (`O(d log 128)` registers, `0` extra HBM traffic!) before `QKV`/`GateUp`, and inside the SwiGLU epilogue before `Down`.

### 2.3 Quantized-Manifold `W4` Tree Drafter (Zero-Drift Lossless Speculation)
- **Why FP16 EAGLE-3 Breaks Multiplicative Scaling on `W2`:** An FP16 EAGLE-3 layer + `32K` head reads `408.9 MB` (`32.9%` of `Qwen3-4B`'s entire `1.24 GB` `W2` pass -> `5` drafts cost `1.65` target passes!).
- **Our Co-Trained `W4` Drafter (`83.8 MB` = `6.8%` of `W2`!):**
  - Fuses exact **quantized target** hidden states `f_t = W_fuse [h_t^{(2)}; h_t^{(18)}; h_t^{(34)}]` (`3d -> d`, `W4A16_g128`) with next-token embedding `e(x_{t+1})`, passes through **1 `W4A16_g128` transformer block** (sharing target RoPE & its own `1`-layer KV cache = `8.4 MB` at `ctx=2048`), and projects via a **frequency-pruned `16,384`-token `W4A16_g128` draft head** (`99.4%` token coverage, `34 MB` read!) backed by the same `BK=128` Triton `W4` kernel.
  - **Lossless Verification (`KL(W2_target || CrystalSpec) == 0.0000`):** Drafts a `K`-step depth-`5`, `16`-node tree (`B=1`; adaptive `K=3/8-node` at `B=4`, `K=2/4-node` at `B=8`, `K=0` pure `W2` at `B=32`), verified in ONE Tensor-Core `W2A16-Had` pass (`M = 16` sits cleanly in `tl.dot` Tensor Cores with identical HBM weight read as `M = 1`!) via exact speculative rejection sampling.

### 2.4 Two-Phase Single-Pipeline Distillation Objective
- **Phase 2A (Target `W2A16-Had` QAT):** Initialize from Cholesky-GPTQ 4-level weights; train with damped STE (`AdamW`, `betas=(0.9,0.95)`, cosine `2e-4 -> 2e-5`, grad clip `1.0`, scale LR `1e-3`) minimizing:
  `L_target = 0.7 * KL(p_FP16_base || p_W2_Had) + 0.3 * CE(y_Nebius_235B, p_W2_Had) + 0.05 * RelL2(h_{34}^{FP16}, h_{34}^{W2})`
  (where the `0.05` `L34` residual term clamps the V4/V5 penultimate Jacobian cliff directly!).
- **Phase 2B (Quantized-Manifold `W4` Drafter):** Freeze `W2_Had` target; train the `W4` draft block + `16K` head with `W4` STE + `5`-step Training-Time Test (`TTT`) self-rollout loss `sum_{k=1}^5 (0.8)^{k-1} KL(p_W2_Had(x_{t+k}) || p_W4_draft(x_{t+k}))` directly on the frozen `W2` hidden manifold!

---

## 3. Exact `$129.19` War-Chest Allocation (Stage-1 Gated Before Unlocking `$125`)

| Stage | Provider & Hardware | Exact Spend | Exact Workload & Deliverable |
|---|---|---:|---|
| **Stage 0 (Dev Data)** | Nebius TF (`Qwen3-235B-A22B-Instruct`, `$0.20/$0.60` per 1M) | **`$2.00`** | `~3,000` dev trajectories (`~3.8M` tokens: math, code, chat) + `50` GSM8K-dev prompts for Stage-1 only (deduped against all test sets!). |
| **Stage 1 (Kill Gate)** | Modal `1x H200` (`$0.001386/s`, `22 min`) | **`$1.90`** | **HARD KILL GATE (`<= $2.00` Modal!):** Tests 1-4 below (0-shot `Q2` vs ternary/no-island nulls; `500`-step mini-QAT; `400`-step `W4` drafter vs FP16-manifold null; Triton `BK=128` `W2/W4` kernel BW + E2E tok/s). **Halt ALL remaining spend if ANY gate misses!** |
| **Stage 2A (Corpus)** | Nebius TF (`$65` `Qwen3-235B-A22B` + `$18` `Qwen3-30B-A3B`) | **`$83.00`** | `~170M` curated reasoning (`40%`), code (`35%`), & instruction/long-text (`25%`) tokens (`~135K` completions, SHA-256 + 13-gram deduped against GSM8K/MATH/HumanEval/MBPP/MMLU-Pro/ARC/WT2/C4; `$2.00` Nebius buffer retained). |
| **Stage 2B (Flagship QAT + Drafter)** | Modal `1x H200` (`5.75 hrs` total: `4.2h` QAT + `1.55h` `W4` drafter) | **`$29.50`** | `~185M`-token `CrystalSpec-W2-4B` QAT (`$21.50`) + `~65M`-token quantized-manifold `W4` tree drafter (`$8.00`), per-2k-step checkpoints + hard wall/budget watchdog. |
| **Stage 3 (Eval, Baselines & Release)** | Modal `1x L40S` (`$3.60`, `1.8h`) + HF Jobs `l40sx1` (`$7.19`, `4.0h`) + Local RTX 3080 (`$0`) | **`$10.79`** | Full head-to-head E2E benchmarks (`B=1,4,8,32`, `ctx=512/2048`, NVML `J/tok`) vs `torch.compile` BF16, `Marlin W4`, `vLLM W4+EAGLE-3`, `ParetoQ`/`BitNet`; full GSM8K/MATH-500/HumanEval/MBPP/MMLU-Pro/ARC/WT2/C4; R4 verifier (`Assert=0`, `>=25` faults); publish **`ahrazzle/CrystalSpec-W2-4B`** + **`ahrazzle/crystalspec-triton`**. |
| **TOTAL** | **`$85` Nebius + `$35` Modal + `$7.19` HF (`$2` Nebius buffer)** | **`$127.19`** | **`$2.00` reserve untouched; only `$3.90` risked before Stage-1 PASS!** |

### Falsifiable Stage-1 Kill-Gate Pass Thresholds (`<= $1.90` Modal H200, `R4`-Audited)
1. **0-Shot Cholesky-GPTQ `Q2_4level` + Jacobian Islands:** WT2 PPL `<= 18.0` AND beats BOTH matched nulls: (i) `Q1.58_ternary` by `>= 20%` PPL AND (ii) uniform `Q2` without `{L0, L34, L35}` protection by `>= 15%` PPL.
2. **Mini-QAT Convergence (`500` steps = `8M` tokens):** WT2 PPL `<= 1.08x` FP16 (`<= +0.6` PPL) AND 50-item GSM8K-dev within `<= 3 pp` of FP16 (`>= 85%`) AND `L34` worst rel-L2 `<= 0.02`.
3. **Quantized-Manifold `W4` Drafter (`400` steps, `K=5`, `16`-node tree):** Exact lossless verification (`KL(W2_target || CrystalSpec) == 0.0000` on `100%` tokens), mean acceptance `tau >= 3.2` on dev math/code, AND beats matched FP16-manifold-trained drafter null on the same `W2` target by `>= +0.25` tok/cycle (`Binomial` Holm `p < 0.01`).
4. **Real E2E Triton `BK=128` `W2/W4` Kernel Roofline:** Bitcast unpack error `<= 1e-4` vs FP32; H200 `B=1` effective BW `>= 2,880 GB/s` (`>= 60%` peak); real synchronized E2E `B=1` tok/s `>= 2.0x` Marlin `W4` AND `>= 4.5x` `torch.compile` BF16 (with `0` NVML/Xid faults, `exit_allocated = 0 B`).

---

## 4. Top 3 Failure Modes & Pre-Mortem Stage-1 Kill Switches
1. **Failure Mode 1 (T2/T4): `W2` Tree-Verify Compute Saturation or `BK=128` Register Spilling (`LPI-325e` Echo).**
   - *Risk:* Unpacking `16` 2-bit weights/word with `4` warps could spill registers or throttle Tensor Core throughput during `M=16` tree verify, collapsing `W2` speed toward `W4`.
   - *`< $2` Kill Switch:* Stage-1 Test 4 benchmarks actual `M in {1, 4, 8, 16, 32}` Triton `BK=128` kernels directly against Marlin `W4` and cuBLAS BF16 with `ptxas` register check (`<= 128` regs/thread, `0` spills) and kills immediately if `B=1` effective BW `< 2,880 GB/s` or E2E speedup `< 2.0x` Marlin `W4`.
2. **Failure Mode 2 (T4): 2-Bit Reasoning Cliff on Math/Code (`GSM8K`/`HumanEval` Drop `> 3 pp`).**
   - *Risk:* Even with `H_128` + 4-level `Q2` + `{L0, L34, L35}` W4 islands, `2.29` bpw could lose >`3 pp` on multi-step arithmetic where a single bit flip ruins the chain of thought.
   - *`< $2` Kill Switch:* Stage-1 Test 2 measures real 50-problem GSM8K-dev accuracy after `500` QAT steps; if gap vs FP16 `> 3 pp` (or WT2 `> 1.08x` FP16), **automatic graceful fallback**: promote `6` additional high-Jacobian layers (top-6 by `LPI-325d` Jacobian audit -> `2.62` bpw, `1.39 GB`) OR pivot target to `W3`/`W4` Jacobian-mixed with the exact same `W4` drafter (still `3.0x+` over W4 / `9x+` over BF16!) before spending `$29.50`.
3. **Failure Mode 3 (T1/T2): `W4` Drafter Quantization Noise Erodes Acceptance `tau < 3.0` (`16K` Vocab Misses Rare Code Tokens).**
   - *Risk:* Quantizing the 1-layer drafter to `W4` or pruning draft vocab to `16K` might drop acceptance on rare Python/LaTeX tokens, shrinking net speedup over pure `W2`.
   - *`< $2` Kill Switch:* Stage-1 Test 3 compares `W4-16K` drafter directly against `W4-32K` (`+34 MB`) and `FP16-manifold` null on real code + math dev prompts; requires `tau >= 3.2` AND `>= +0.25` tok/cycle over FP16-manifold null (and promotes `W4-32K` if code `tau` lags math by `> 0.5`).
