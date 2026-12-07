# EXP-SILIQWEN4-QSA-INDEXER — Synthesizing & Upgrading `Qwen/Qwen4-35B-A3B`'s QSA MQA Sparse-Attention Indexer

> **Governance & Verification Stamp (`SOP-12`, `Law 2/2b/3/4/5`, `H4`, `CS-04`):**
> - **Execution Mode:** Strict CPU-only (`CUDA_VISIBLE_DEVICES=""`), `WEIGHTS=0` locally, `PYTHONDONTWRITEBYTECODE=1`, `0` bare `assert`s, `H4` compliant, `0` secrets.
> - **Zero-Peeking Split Discipline:** All quantization scales, `D¹/D²/D³` refresh thresholds, and `Q4` calibration parameters selected **strictly on primary seeds `0..4` ONLY** (`PREREG_QWEN4_QSA_INDEXER.json`, `sha256:e1ca229b1f99f08026462e0b5a116b77afe6db5320b1f3b60a40c9348338a2b0`), frozen verbatim, and evaluated **ONCE** on held-out blind (`10..14`) and fresh blind (`20..24`).
> - **Bit-Exact `3× -I` Parity:** Identical stdout (`8d67bb6b7e19cea2748c8e156d6859c600079c1a854419c397ca64963c41e2e5`) and full result JSON (`6a5046150d8ef7e51d4d104f9923a3eed54200fff60ad2b50d067e153372762a`, payload `07f5edcbc72b74aa86da2df074df7bbd5cf3d997af65bfcbb7ff5f54bf132635`) across `-I -B`, `-I -O -B`, and `-I -B -W error`, with `11/11` R5 fault controls PASS.
> - **Explicit `CS-04` Scope Disclosure:** Part 1 (`int`/`Fraction` anatomy, VRAM, roofline speed, and `D³=0` spherical design proofs) is an **exact oracle** grounded directly in live `Qwen/Qwen4-35B-A3B` metadata (`config.json`, `tensor_shapes_exact.json`, `qwen4_fp8_config.json`) and upstream `transformers`/`vLLM` QSA source code. Part 2 (`Q0..Q5`) is a **controlled `$0` CPU benchmark** executing the exact upstream `Qwen4ExpTextQSAIndexer` forward equations on synthetic long-context (`T = 1024..4096`) multi-needle + distractor-cluster + curved-reasoning trajectories (not pretrained 35B weights); real-weight validation on Brev `sm_120a` is the gated next step.

---

## Executive Summary & Blind Verdicts (`Q0..Q5`)

Synthesizing our verified **`DetReduce-Core Fix A`** (`0`-ULP `int64`), **`T3` Hadamard-domain `D₄/4D₄ + H64` (`2.125 bpw`, `0 B` LUT, `D³=0`) & `E₈/16E₈ + H64` (`4.125 bpw`)**, and **pre-RoPE `D³-EMA` query-jerk adaptive scan caching** directly onto `Qwen/Qwen4-35B-A3B`'s exact block-4 weight-free MQA QSA indexer yields a **zero-retrain drop-in upgrade (`Q5`)** that **PASSES `GO_MERGE_SLQW_V4`** on both blind splits (`10..14` and `20..24`):

| Arm | Upgrade Mechanism | Blind `10..14` Key Metrics | Blind `20..24` Key Metrics | Preregistered Verdict & Honest Nuance |
| :--- | :--- | :--- | :--- | :--- |
| **`Q0`** | Exact upstream `QSAIndexer` (`FP32` ref) + naive `BF16`/`FP16`/`FP32` split-K | `100.0%` recall, `0.874%` L2 vs dense; **`BF16` flips `4/5` seeds (`10.79%`, `3/20` sets)** | `100.0%` recall, `1.043%` L2 vs dense; **`BF16` flips `5/5` seeds (`17.11%`, `3/20` sets)** | **`PASS`** — confirms exact sparse baseline & real split-K boundary instability (`FP16` flips `2/5` on `10..14`; `FP32` drifts `18K–199K` ULPs). |
| **`Q1`** | `+ DetReduce-Core Fix A` (`Q_safe` `int64` tree + canonical `(-score, idx)` tie-break) | **`1/20` sets (`0.00%` flips, `0` ULP, `5/5` seeds)**, `+0.0000` Δrecall | **`1/20` sets (`0.00%` flips, `0` ULP, `5/5` seeds)**, `+0.0000` Δrecall | **`PASS` (UNANIMOUS `5/5` & `5/5`)** — 100% eliminates Top-`K` drift & host-sync tie loops with zero recall loss. |
| **`Q2`** | `+ T3` Hadamard-domain `D₄/4D₄+H64` (`2.125 bpw`, `85 B/tok`, `0 B` LUT) & `E₈+H64` (`4.125 bpw`, `165 B/tok`) | `D₄`: **`9.69 dB` vs `7.00 dB` `Z¹` (`5/5` MSE, `5/5` vs `Z¹+H64` `9.37 dB`)**, `100%` rec, `0.224%` L2 (`3/5` vs `Z¹`); `E₈`: **`20.60 dB` vs `15.07 dB` (`5/5`)**, `0.063%` L2 | `D₄`: **`9.73 dB` vs `6.92 dB` `Z¹` (`5/5` MSE, `5/5` vs `Z¹+H64` `9.41 dB`)**, `100%` rec, `0.186%` L2 (`4/5` vs `Z¹`); `E₈`: **`20.70 dB` vs `14.93 dB` (`5/5`)**, `0.075%` L2 | **`PARTIAL` (Strict Gate Miss on 1 clause: `3/5` vs `>=4/5` `10..14` `D₄` L2; `PASS` on MSE `5/5`, recall `5/5`, `0.0` RT, `D³=0`, & `B2 Pro 128K` VRAM unlock!)** |
| **`Q3`** | `+ D³-EMA` Pre-RoPE Query-Jerk Adaptive Caching (`M₃ = \|\|Δ³ q̄_pre\|\|`) vs Stride/`D¹`/`D²`/Post-RoPE | **`3.64×` scans (`0.304`)**, `100%` rec (`5/5` vs Stride `93.3%`), **`0.103%` L2 (`66×` lower than Stride `6.83%`, `5/5`)**, lowest mean L2 vs `D¹` (`0.121%`), `D²` (`0.115%`), Post-RoPE (`0.120%`, `4/5`) | **`4.00×` scans (`0.254`)**, `100%` rec (`5/5` vs Stride `94.2%`), **`0.081%` L2 (`73×` lower than Stride `5.98%`, `5/5`)**, lowest mean L2 vs `D¹` (`0.091%`), `D²` (`0.090%`), Post-RoPE (`0.095%`, `4/5`) | **`PARTIAL` (Strict Gate Miss: `D¹` ties `D³` at `100%` recall ceiling; honest high-noise wall exposed!)** — crushes Fixed Stride `5/5` (`66×–73×` L2) & beats Post-RoPE `4/5` both splits; frozen unnormalized `D³` saturates to `1.04×` under `5.7×` noise (`[1,2,6,20,70]` wall -> normalize in prod!). |
| **`Q4`** | `Snowflake β=0.55` + `Cataglyphis S¹/T^k` + `O(1)` Asym-BG (**Zero-Shot vs Tiny-Cal**) | `Q4a`/`Q4b` ZS: **worse std L2 (`+7.3%`/`+3.3%`) & `0.0%` hard rec**; `Q4c` ZS Asym-BG: **`100.0%` hard rec (`5/5`, `345×` lower L2)**, std L2 `2.6×` higher; `Q4d` Tiny-Cal: **`60.97%` hard rec (`5/5`), `0.687` vs `1.006` L2 (`4/5`)** | `Q4a`/`Q4b` ZS: **worse std L2 (`+43.1%`/`+2.7%`) & `0%–2.4%` hard rec**; `Q4c` ZS Asym-BG: **`96.5%` hard rec (`5/5`, `13.6×` lower L2)**, std L2 `2.5×` higher; `Q4d` Tiny-Cal: **`66.67%` hard rec (`5/5`), `0.487` vs `1.005` L2 (`5/5`)** | **`Q4a`/`Q4b`: `KILL_ZERO_SHOT`** (opposes pretrained MQA dot-product geometry); **`Q4c`: `PASS_HARD_DISTRACTOR`** (opt-in/gated only due to clean-query trade-off); **`Q4d`: `PASS_TINY_CAL`** (optional Brev micro-cal add-on). |
| **`Q5`** | **Full Zero-Retrain Drop-In (`Q1 + Q2 + Q3`)** — `D₄` `2.125 bpw` & `E₈` `4.125 bpw` | **`Q5-D4`**: `1/20` (`0` ULP), **`3.64×` scans**, `100%` rec, **`0.232%` L2 vs `Q0`** (`0.980%` vs dense); **`Q5-E8`**: **`0.114%` L2 vs `Q0`** (`0.896%` vs dense) | **`Q5-D4`**: `1/20` (`0` ULP), **`4.00×` scans**, `100%` rec, **`0.213%` L2 vs `Q0`** (`1.162%` vs dense); **`Q5-E8`**: **`0.107%` L2 vs `Q0`** (`1.064%` vs dense) | **`PASS_GO_MERGE_SLQW_V4` (BOTH `D₄` & `E₈`!)** — `<0.24%` L2 vs `Q0` (`4×` below `<1%` ceiling), `0`-ULP deterministic, `12.6×–50.2×` lower indexer HBM read, **unlocks `128K` on `B2 Pro` `8 GiB` (`+44.36 MiB` free)!** |

---

## 1. Exact Verified `Qwen/Qwen4-35B-A3B` QSA + MQA Indexer Anatomy (`WEIGHTS=0`)

Verified line-by-line from `scratch/qwen4_meta/config.json`, `tensor_shapes_exact.json`, `qwen4_fp8_config.json`, `transformers/models/qwen4_exp/modeling_qwen4_exp.py` (`L160-184`, `L650-792`, `L857-915`), `halo_qwen4_sparse.py`, and `vllm/models/qwen4_exp/nvidia/indexer_qsa.py`:

### 1.1 Exact Layer Topology & Tensor Inventory
- **Hybrid 3:1 Cadence (`40` layers):** `30` Gated DeltaNet (`linear_attention`) layers + **`10` Qwen Sparse Attention (`full_attention`) layers** at indices `{3, 7, 11, 15, 19, 23, 27, 31, 35, 39}` (+ `1` QSA layer inside optional `mtp.layers.0`).
- **Main QSA Attention (`Qwen4ExpTextAttention`):** GQA `16` Q heads / `2` KV heads (`8:1` ratio), `head_dim = 256`, `q_proj [8192, 2048]` split 50/50 into `(Q, gate)` (`4096` each), Gemma-style `(1.0 + weight)` `Qwen4ExpTextRMSNorm(256)` on Q and K (`eps = 1e-6`), partial interleaved M-RoPE (`partial_rotary_factor = 0.25` → **`rotary_dim = 64`**, `mrope_section = [11, 11, 10]`, `rope_theta = 10,000,000`), sigmoid output gate `attn_out * sigmoid(gate)` before `o_proj [2048, 4096]`.
- **MQA Indexer Tensors (`30` core tensors = `13,109,760` params = `0.0244 GiB` BF16; `+3` MTP tensors = `1,310,976` params):**
  - `model.language_model.layers.{L}.self_attn.indexer.index_qk_proj.weight`: **`[640, 2048]` BF16** (`bias=False`), where `640 = (4 + 1) × 128`.
  - `model.language_model.layers.{L}.self_attn.indexer.q_layernorm.weight`: **`[128]` BF16** (`Qwen4ExpTextRMSNorm`, `(1.0 + w)` in FP32).
  - `model.language_model.layers.{L}.self_attn.indexer.k_layernorm.weight`: **`[128]` BF16** (`Qwen4ExpTextRMSNorm`, `(1.0 + w)` in FP32).
  - **Official FP8 Protection Catch:** Inspecting `qwen4_fp8_config.json`, **all `11 / 11` `index_qk_proj` layers** (`10` core + `1` MTP) are explicitly listed in `modules_to_not_convert` — confirming Qwen itself protects indexer weights from naive FP8 quantization (matching our `B2 Pro` `MXFP8 8.25 bpw` weight protection).

### 1.2 Exact Upstream QSA Indexer Forward Equations (`modeling_qwen4_exp.py:L722-791`)
Unlike DeepSeek V3.2 DSA (which adds a learned per-head `weights_proj`), Qwen4's QSA indexer is **weight-free across its `H_idx = 4` query heads** and uses **4-token block compression (`indexer_compress_ratio = 4`)**:

1. **Projection & Split:** $[Q_{\text{raw}}, K_{\text{raw}}] = \mathrm{split}(X W_{\text{index\_qk}}^\top,\; [512, 128])$, with $Q_{\text{raw}} \in \mathbb{R}^{B \times S \times 4 \times 128}$ and $K_{\text{raw}} \in \mathbb{R}^{B \times S \times 128}$.
2. **Query Pipeline:** $Q_{\text{pre}} = \mathrm{RMSNorm}_{1+w_q}(Q_{\text{raw}})$, then apply partial `RoPE-64` on dims `0..63` (leaving dims `64..127` as **50% NoPE position-invariant semantic coordinates**):
   $$Q_{\text{rot}}[t] = \mathrm{ApplyRoPE}_{64}(Q_{\text{pre}}[t], \cos[t], \sin[t]).$$
3. **Block-4 Compressed Key Pipeline (Critical Pool-Before-Norm Order!):**
   Group visible token keys into $N_{\text{blk}} = \lfloor T / 4 \rfloor$ complete 4-token blocks:
   $$K_{\text{pool}}[b] = \mathrm{cast}_{\text{dtype}}\!\left(\frac{1}{4}\sum_{j=0}^{3} K_{\text{raw}}^{\text{fp32}}[4b + j]\right), \quad K_{\text{norm}}[b] = \mathrm{RMSNorm}_{1+w_k}(K_{\text{pool}}[b]),$$
   $$K_{\text{blk}}[b] = \mathrm{ApplyRoPE}_{64}(K_{\text{norm}}[b], \cos[4b], \sin[4b]).$$
   *(Architectural Catch: `transformers` stores all `T` raw BF16 keys (`2,560 B/tok`) and re-pools; `vLLM` caches `N_blk` compressed BF16 block keys (`640 B/tok`) plus a rolling tail buffer (`3 × 10 × 128 × 2 B = 7,680 B` constant for single-sequence decode)!)*
4. **Exact Block Scoring & Hard Sparse Mask:**
   $$s(Q_t, b) = \frac{1}{\sqrt{128}} \sum_{h=0}^{3} \mathrm{ReLU}\!\left(\langle Q_{\text{rot}}[t, h],\, K_{\text{blk}}[b] \rangle\right).$$
   Select $\mathrm{TopK}(s(Q_t, \cdot),\, \min(512, N_{\text{blk}}))$ blocks, expand each selected block $b \mapsto \{4b, 4b+1, 4b+2, 4b+3\}$, append the $T \bmod 4 \le 3$ tail tokens (**`<= 2,051` tokens total**), and mask main GQA attention strictly to those selected tokens.
5. **Hadamard-Domain Zero-Inverse Scoring Identity (`Q2` Breakthrough):**
   Because $K_{\text{blk}}[b]$ is stored post-norm and post-RoPE and enters **exclusively** inside $\langle Q_{\text{rot}}[t, h], K_{\text{blk}}[b] \rangle$, applying orthogonal Sylvester $H_{64} \oplus H_{64}$ (`rotary_dim = 64` cleanly aligns with the `64|64` RoPE/NoPE boundary!) yields:
   $$\langle Q_{\text{rot}}[t, h],\, K_{\text{blk}}[b] \rangle = \langle (H_{64} \oplus H_{64}) Q_{\text{rot}}[t, h],\, (H_{64} \oplus H_{64}) K_{\text{blk}}[b] \rangle \quad (\text{verified err } 1.42 \times 10^{-14}).$$
   We quantize and store $\tilde{K}_{\text{blk}}[b] = (H_{64} \oplus H_{64}) K_{\text{blk}}[b]$ once per 4 tokens at write time (`O(1)`), transform only the `4` query heads once per decode token (`3,072` adds), and score **directly in the Hadamard domain with ZERO per-block inverse `H64` ops**!

### 1.3 Internal `Moissanite-Labs` Reuse Audit
- **`Moissanite-Labs/silikernels` (`detreduce_core/detreduce_core.py`):** Direct reuse of `ceil_pow2`, `safe_radix_shift`, exact OCP `FP8 E4M3` (`127` finite values), and `Q_safe` `int64` tree summation for `Q1`.
- **`Moissanite-Labs/siliqwen` (`siliqwen4_codecs.py`, `siliqwen4_runtime.py`):** Direct reuse of `D₄/4D₄+H64` (`2.125 bpw`, `17 B / 64 el`, `0 B` LUT), `E₈/16E₈+H64` (`4.125 bpw`, `33 B / 64 el`), and `QSAIndexerConfig`/`QSAIndexerBackend` pluggable hook (upgraded in Section 4 below).
- **`Moissanite-Labs/siliquant` (`lattice/lattices.py`):** Exact Conway–Sloane `D₄` / `E₈` nearest-point lattice geometry verified with zero-float `Fraction` proofs (`D₄`: `24` roots, `256` cosets, `D³ = 0/1`, `S³` 5-design `E[u_i⁴] = 1/8, E[u_i² u_j²] = 1/24`; `E₈`: `240` roots, `D³ = 0/1`, `S⁷` 7-design `E[u_0⁴] = 3/80, E[u_0⁶] = 1/64`; negative control `Z¹ INT4 [-8,7]` cubic bias `-512 ≠ 0`).
- **`Moissanite-Labs/holoemit`:** Kernel-verified `sm_86` PTX (`<=31` regs, `0` spills) / `AVX-512` ternary bit-ops (`lop3.b32` / `vpternlogd`) directly accelerate 0-LUT `D₄/4D₄` coset bit-unpacking and SECDED-protected KV/indexer caches.

---

## 2. Exact Zero-Float (`int`/`Fraction`) Cache Footprint & Updated `B2 Pro` `8 GiB` Max-Context / Speed KPIs

Per `qwen4_8gb_budget_verified.json` (`B2 Pro`, `2.125 bpw` `184/256` hot GPU experts):
- **Fixed `8 GiB` (`8,589,934,592 B`) VRAM Overhead:** `7,368,336,012 B` GPU weights (`6.8623 GiB`) + `343,932,928 B` CUDA runtime & P7 scratch (`328.00 MiB`) + `65,028,096 B` constant FP32 GDN/conv1d/PLE-conv state (`62.016 MiB`) = **`7,777,297,036 B` (`7.2432 GiB`)**.
- **Exact Available VRAM for QSA KV + QSA Indexer Cache:** **`812,637,556 B` (`774.99 MiB`)**.
- **Per-Token Element Counts (`10` core QSA layers):** Main QSA KV = `10 × 2 × 2 × 256 = 10,240 el/tok` (`NVFP4 4.5 bpw = 5,760 B/tok`); QSA Indexer = `1,280 el/tok` uncompressed / **`320 el/tok` block-4 compressed** (`+ 7,680 B` const 3-tok tail).

### 2.1 Exact Cache Footprint & `B2 Pro` `8 GiB` Max-Context Expansion (`32K..1M`)

| Cache Mode (`10L` QSA) | KV `B/tok` | Idx `B/tok` | Total VRAM `B/tok` | Idx Savings vs `BF16` / `B2-Base` / `vLLM` / `FP8c4` | **`B2 Pro` `8 GiB` Max Ctx** | `64K` Free (`MiB`) | `128K` Free (`MiB`) | `256K` Free (`MiB`) | `1M` Idx Only (`MiB`) |
| :--- | ---: | ---: | ---: | :--- | ---: | ---: | ---: | ---: | ---: |
| `BF16` KV + `BF16` Idx (Uncomp, `transformers`) | `20,480` | `2,560` | `23,040` | `1.00× / 0.50× / 0.25× / 0.13×` | `34.44K` | `-665.01` (OOM) | `-2,105.01` (OOM) | `-4,985.01` (OOM) | `2,560.00` |
| `FP8` KV + `FP8` Idx (Uncomp) | `10,240` | `1,280` | `11,520` | `2.00× / 1.00× / 0.50× / 0.25×` | `68.89K` | `+54.99` | `-665.01` (OOM) | `-2,105.01` (OOM) | `1,280.00` |
| **`B2 Pro` Baseline (`NVFP4` KV + `FP8` Idx Uncomp)** | `5,760` | `1,280` | `7,040` | `2.00× / 1.00× / 0.50× / 0.25×` | **`112.72K`** | **`+334.99`** | **`-105.01` (OOM)** | `-985.01` (OOM) | `1,280.00` |
| `NVFP4` KV + `BF16` Idx Comp-4 (`vLLM` default) | `5,760` | `640` | `6,400` | `4.00× / 2.00× / 1.00× / 0.50×` | `124.00K` | `+374.98` | `-25.02` (OOM) | `-825.02` (OOM) | `640.01` |
| `NVFP4` KV + `FP8` Idx Comp-4 | `5,760` | `320` | `6,080` | `8.00× / 4.00× / 2.00× / 1.00×` | `130.52K` | `+394.98` | `+14.98` | `-745.02` (OOM) | `320.01` |
| **`Q2-E8` (`NVFP4` KV + `E₈+H64` `4.125 bpw` Idx)** | `5,760` | **`165`** | **`5,925`** | **`15.52× / 7.76× / 3.88× / 1.94×`** | **`133.94K`** | **`+404.67`** | **`+34.36` (FITS!)** | `-706.27` (OOM) | `165.01` |
| **`Q2-D4` (`NVFP4` KV + `D₄/4D₄+H64` `2.125 bpw` Idx)** | `5,760` | **`85`** | **`5,845`** | **`30.12× / 15.06× / 7.53× / 3.76×`** | **`135.77K` (+20.4%)** | **`+409.67`** | **`+44.36` (FITS!)** | `-686.27` (OOM) | **`85.01`** |
| *Escape 1:* `D₄/4D₄+H64` `2.125 bpw` **KV + Idx** | `2,720` | `85` | `2,805` | `30.12× / 15.06× / 7.53× / 3.76×` | **`282.91K` (+151%)** | `+599.67` | `+424.36` | **`+73.73` (FITS!)** | `85.01` |
| *Escape 2:* **QSA-Tiered VRAM `D₄` Idx + Host-RAM `NVFP4` KV** | `0` *(RAM)* | **`85`** | **`85`** *(+`11.27 MiB` hot KV)* | `30.12× / 15.06× / 7.53× / 3.76×` | **`1M+` Native** (`+678.7 MiB` @ 1M!) | `+758.41` | `+753.09` | **`+742.47` (FITS!)** | **`85.01`** *(`5.625 GiB` RAM KV)* |

> **Honest `256K` Wall (`Law 4/5`):** Compressing the MQA indexer alone (`1,280 → 85 B/tok`, `15.06×`) saves `156.25 MiB` at `128K` and **decisively unlocks full `128K` (`131,072` tokens) inside `8 GiB` VRAM on `B2 Pro` (`+44.36 MiB` free vs `-105.01 MiB` OOM baseline and `-25.02 MiB` OOM vLLM BF16)**, expanding max 100%-VRAM context from `112.72K → 135.77K` (`+20.4%`). However, `256K` in 100%-VRAM with `NVFP4` KV (`5,760 B/tok` = `1,440 MiB` alone) is **mathematically impossible on `8 GiB`** (`-686.27 MiB`). Reaching `256K`–`1M` on `B2 Pro` requires either **`D₄+H64` `2.125 bpw` KV** (`282.91K` 100%-VRAM) or **QSA-Tiered Host-KV** — which `Q5` uniquely makes ultra-low-stall because **100% of the `1M` native indexer fits in just `85.01 MiB` VRAM** while each decode step fetches at most `11.27 MiB` of selected KV (`<= 2,051` tokens, amortized to `~3.4 MiB` under `Q3` `D³` cache hits)!

### 2.2 Exact Indexer Scan FLOPs, HBM Traffic & End-to-End `B2 Pro` Roofline Speed Gain (`Q5` at Conservative `30%` Scan Rate)

| Context `T` (`N_blk`) | Full-Scan Idx MFLOPs/tok | Idx HBM Read (`MiB/tok`): `FP8-uncomp` / `vLLM-BF16` / `FP8-c4` | **`Q2-D4` Full** (`MiB/tok`) | **`Q5` (`30%` scan)** (`MiB/tok`) | **Indexer HBM Cut (`Q5`)** vs `FP8-u` / `vLLM` / `FP8-c4` | **E2E `B2 Pro` GPU Roofline Gain** vs `FP8-uncomp` / `vLLM-BF16` |
| :--- | ---: | :--- | ---: | ---: | :--- | :--- |
| **`64K`** (`16,384`) | `167.77` | `80.00` / `40.00` / `20.00` | `5.31` | **`1.59`** | **`50.20× / 25.10× / 12.55×`** | **`+5.60%` / `+2.74%`** (`243.3 tok/s` GPU roof) |
| **`128K`** (`32,768`) | `335.54` | `160.00` / `80.00` / `40.00` | `10.63` | **`3.19`** | **`50.20× / 25.10× / 12.55×`** | **`+11.19%` / `+5.48%`** (`243.0 tok/s` GPU roof) |
| **`256K`** (`65,536`) | `671.09` | `320.00` / `160.00` / `80.00` | `21.25` | **`6.38`** | **`50.20× / 25.10× / 12.55×`** | **`+22.34%` / `+10.94%`** (`242.5 tok/s` GPU roof) |
| **`1M`** (`262,144`) | `2,684.35` | `1,280.00` / `640.00` / `320.00` | `85.00` | **`25.50`** | **`50.20× / 25.10× / 12.55×`** | **`+88.15%` / `+43.18%`** (`239.2 tok/s` GPU roof) |

*(Note: Actual blind `Q5` scan rates were `30.4%` on `10..14` [`3.64×`] and `25.4%` on `20..24` [`4.00×`], giving `49.5×–59.3×` standalone indexer HBM reduction vs `FP8-uncomp` and `12.4×–14.8×` vs `FP8-comp4`; end-to-end `B2 Pro` GPU decode includes `1,386.39 MiB/tok` active weights + `11.27 MiB/tok` active sparse KV.)*

---

## 3. Complete 15-Seed (`0..4` Primary → `10..14` & `20..24` Blind) Benchmark Results

Frozen hyperparameters selected **strictly on primary seeds `0..4` ONLY**: `d4_scale_mult=0.85`, `e8_scale_mult=0.34`, `z1_2b_clip_mult=1.60`, `z1_h64_2b_clip_mult=1.35`, `z1_4b_clip_mult=4.00`, `q3_fixed_stride=4`, `q3_thresh_d1=2.791788`, `q3_thresh_d2=3.407205`, `q3_thresh_d3_raw=14.817157`, `q3_thresh_d3_ema=5.412139`, `q3_thresh_d3_post_rope=5.721355`, `q4c_asym_bg_lambda=1.0`, `q4d_cal = (w_heads=[1,1,1,1], w_snow=-0.511738, w_bg=+0.152330, w_ring=+0.098855)`.

### 3.1 `Q0` & `Q1` — Split-K / Batch / Permutation Top-`K` Stability (`20` Perturbations)

| Arm | Split `0..4` (Primary) | **Blind `10..14` (Held-Out)** | **Blind `20..24` (Fresh)** | Verdict |
| :--- | :--- | :--- | :--- | :--- |
| `Q0_bf16_splitk` | `4/20` sets, `11.58%` flips (`4/5` seeds), `1.013e9` ULP | `3/20` sets, **`10.79%` flips (`4/5` seeds)**, `1.016e9` ULP | `3/20` sets, **`17.11%` flips (`5/5` seeds)**, `1.016e9` ULP | Unstable baseline |
| `Q0_fp16_splitk` | `1/20` sets, `0.00%` flips, `9.820e8` ULP | `2/20` sets, **`5.00%` flips (`2/5` seeds)**, `9.864e8` ULP | `1/20` sets, `0.00%` flips, `9.795e8` ULP | Boundary flips present |
| `Q0_fp32_splitk` | `1/20` sets, `0.00%` flips, `41,266` ULP | `1/20` sets, `0.00%` flips, `199,371` ULP | `1/20` sets, `0.00%` flips, `18,386` ULP | Nonzero ULP drift |
| **`Q1_detreduce_fix_a_int64`** | **`1/20` sets, `0.00%` flips, `0` ULP, `+0.0000` Δrec** | **`1/20` sets, `0.00%` flips (`0/5`), `0` ULP, `+0.0000` Δrec** | **`1/20` sets, `0.00%` flips (`0/5`), `0` ULP, `+0.0000` Δrec** | **`PASS` (`5/5` & `5/5`)** |

### 3.2 `Q2` — Hadamard-Domain `D₄/4D₄+H64` (`2.125 bpw`) & `E₈+H64` (`4.125 bpw`) vs Matched-`bpw` Scalar `ℤ¹` & `FP8`/`BF16`

| Arm (`10L` Comp-4 `B/tok`) | Blind `10..14` MSE (`SQNR dB`) | Blind `10..14` Rec / Jac / `L2 vs Q0` | Blind `20..24` MSE (`SQNR dB`) | Blind `20..24` Rec / Jac / `L2 vs Q0` | Win Rate vs Matched `Z¹` (`10..14` / `20..24`) |
| :--- | ---: | :--- | ---: | :--- | :--- |
| `Q0_bf16_comp4` (`640`) | `0.00000` (`55.61`) | `1.0000` / `1.0000` / `0.0000%` | `0.00000` (`55.59`) | `1.0000` / `0.9979` / `0.0086%` | Reference |
| `Q0_fp8_e4m3_comp4` (`320`) | `0.00094` (`31.58`) | `1.0000` / `0.9928` / `0.0086%` | `0.00096` (`31.56`) | `1.0000` / `0.9897` / `0.0352%` | `FP8` baseline |
| `Q0_z1_scalar_4125bpw` (`165`) | `0.04227` (`15.07`) | `1.0000` / `0.9566` / `0.1047%` | `0.04429` (`14.93`) | `1.0000` / `0.9540` / `0.1155%` | Matched `4.125 bpw` ctrl |
| **`Q2_e8_16e8_h64_4125bpw`** (`165`, `RT=0.0`) | **`0.01179` (`20.60`)** | **`1.0000` / `0.9770` / `0.0634%`** | **`0.01165` (`20.70`)** | **`1.0000` / `0.9730` / `0.0751%`** | **`5/5` & `5/5` MSE (`3.59×–3.80×` cut, `+5.5–5.8 dB`)** |
| `Q0_z1_scalar_2125bpw` (`85`) | `0.27147` (`7.00`) | `1.0000` / `0.9091` / `0.2318%` | `0.27999` (`6.92`) | `1.0000` / `0.9012` / `0.2899%` | Matched `2.125 bpw` ctrl |
| `Q0_z1_h64_ablation_2125bpw` (`85`) | `0.15653` (`9.37`) | `1.0000` / `0.9136` / `0.2568%` | `0.15683` (`9.41`) | `1.0000` / `0.9177` / `0.2141%` | Isolates `H64` vs `D₄` |
| **`Q2_d4_4d4_h64_2125bpw`** (`85`, `RT=0.0`) | **`0.14550` (`9.69`)** | **`1.0000` / `0.9226` / `0.2242%`** | **`0.14573` (`9.73`)** | **`1.0000` / `0.9200` / `0.1858%`** | **`5/5` & `5/5` MSE (`-46.4%..-48.0%`, `5/5` vs `Z¹+H64` `-7.0%`); L2 `3/5` & `4/5`** |

*Key `Q2` Finding:* `H64` removes heavy-tailed channel outliers (`-42.3%` to `-44.0%` MSE), and `D₄/4D₄` (`0 B` LUT, `D³=0`, exact `S³` 5-design) delivers an **additional `-7.0%` (`+0.32 dB`) pure lattice MSE reduction on `5/5` & `5/5` blind seeds** (approaching Conway–Sloane's `-8.1%` theoretical granular ceiling!). `E₈+H64` (`4.125 bpw`) delivers **`+5.53 to +5.77 dB` (`3.59×–3.80×` MSE cut)** and `0.063%–0.075%` L2 error at only `165 B/tok` (`+34.36 MiB` free at `128K` on `B2 Pro`).

### 3.3 `Q3` — `D³` Query-Jerk Adaptive Indexer Caching (`48`-Step Curved Arcs + Topic Shifts + High-Noise & Post-RoPE Controls)

| Policy | Blind `10..14` Scan (`Spd`) | Blind `10..14` Rec / `L2 vs Q0` | Blind `20..24` Scan (`Spd`) | Blind `20..24` Rec / `L2 vs Q0` | Honest Verdict |
| :--- | ---: | :--- | ---: | :--- | :--- |
| `Q3_fixed_stride` (`S=4`) | `0.250` (`4.00×`) | `0.9333` / `6.8304%` | `0.250` (`4.00×`) | `0.9417` / `5.9764%` | Lags every topic shift |
| `Q3_d1_vel` (pre-RoPE) | `0.246` (`4.11×`) | `1.0000` / `0.1209%` | `0.246` (`4.08×`) | `1.0000` / `0.0914%` | Strong simpler baseline |
| `Q3_d2_acc` (pre-RoPE) | `0.263` (`3.82×`) | `1.0000` / `0.1152%` | `0.258` (`3.89×`) | `1.0000` / `0.0900%` | Mid-tier |
| `Q3_d3_raw` (pre-RoPE) | `0.300` (`3.60×`) | `1.0000` / `0.1046%` | `0.275` (`3.80×`) | `1.0000` / `0.0791%` | Clean win, higher scan jitter |
| **`Q3_d3_ema_pre_rope` (`M₃`)** | **`0.304` (`3.64×`)** | **`1.0000` / `0.1034%`** | **`0.254` (`4.00×`)** | **`1.0000` / `0.0813%`** | **`5/5` & `5/5` vs Stride (`66×–73×` L2); `4/5` & `4/5` vs Post-RoPE; lowest mean L2 vs `D¹`/`D²`** |
| `Q3_d3_ema_post_rope` (ablation) | `0.221` (`4.55×`) | `1.0000` / `0.1199%` | `0.217` (`4.63×`) | `1.0000` / `0.0948%` | Degraded by `RoPE-64` phase oscillation (`4/5` worse L2 on both splits) |
| *Stress:* `Q3_stress_noisy_d1` (`5.7×` noise) | `1.000` (`1.00×`) | `1.0000` / `0.0000%` | `1.000` (`1.00×`) | `1.0000` / `0.0000%` | Frozen thresh saturates safely (no accuracy loss) |
| *Stress:* `Q3_stress_noisy_d3_ema` (`5.7×` noise) | `0.958` (`1.04×`) | `1.0000` / `0.0074%` | `0.958` (`1.04×`) | `1.0000` / `0.0113%` | **HONEST WALL (`[1,2,6,20,70]`): unnormalized threshold saturates → use running-quantile normalization in prod!** |

### 3.4 `Q4` — Honest Zero-Retrain vs Tiny-Calibration Split (`Cataglyphis S¹/T^k` + `P429` Snowflake `β=0.55` + `O(1)` Asym-BG)

| Sub-Arm (Mode) | Blind `10..14` Standard Rec / `L2_dense` | Blind `10..14` Hard-Distractor Rec / `L2_dense` | Blind `20..24` Standard Rec / `L2_dense` | Blind `20..24` Hard-Distractor Rec / `L2_dense` | Honest Ruling |
| :--- | :--- | :--- | :--- | :--- | :--- |
| `Q0_fp32_ref` (Pretrained MQA) | `1.0000` / `0.8467%` | `0.0000` / `100.62%` | `1.0000` / `1.0231%` | `0.0000` / `100.53%` | Baseline (crushed by dense BG distractors) |
| **`Q4a_zeroshot_snowflake_b055`** | `1.0000` / **`0.9088%` (+7.3% worse)** | `0.0000` / `100.66%` | `1.0000` / **`1.4644%` (+43.1% worse)** | `0.0236` / `101.70%` | **`KILL_ZERO_SHOT`** (hurts pretrained dot-product MQA!) |
| **`Q4b_zeroshot_cataglyphis_ring`** | `1.0000` / **`0.8748%` (+3.3% worse)** | `0.0000` / `100.62%` | `1.0000` / **`1.0506%` (+2.7% worse)** | `0.0000` / `100.53%` | **`KILL_ZERO_SHOT`** (uncalibrated ring adds noise) |
| **`Q4c_zeroshot_asym_bg_centroid`** (`O(1)` `μ̂_bg`) | `1.0000` / **`2.2155%` (trade-off!)** | **`1.0000` / `0.2915%` (`5/5`, `345×` cut!)** | `1.0000` / **`2.5538%` (trade-off!)** | **`0.9653` / `7.3735%` (`5/5`, `13.6×` cut!)** | **`PASS_HARD_DISTRACTOR`** (keep **opt-in / distractor-gated**, NOT always-on!) |
| **`Q4d_tinycal_cataglyphis_snowflake`** (`7` params) | `1.0000` / `1.1464%` | **`0.6097` / `68.71%` (`5/5` rec, `4/5` L2)** | `1.0000` / `1.3230%` | **`0.6667` / `48.73%` (`5/5` rec, `5/5` L2)** | **`PASS_TINY_CAL`** (`w_snow=-0.512 < 0` proves Snowflake opposes pretrained dot products while `w_bg=+0.152` + `w_ring=+0.099` rescue hard distractors!) |

### 3.5 `Q5` — Full Zero-Retrain Drop-In Synthesis (`Q1 + Q2 + Q3`) & Multi-Context Scaling (`T = 1024..4096`)

| Drop-In Stack (`Q1 + Q2 + Q3`) | Idx `B/tok` | Blind `10..14` (`1/20` / `Spd` / Rec / `L2 vs Q0` / `L2 dense`) | Blind `20..24` (`1/20` / `Spd` / Rec / `L2 vs Q0` / `L2 dense`) | Verdict |
| :--- | ---: | :--- | :--- | :--- |
| **`Q5_dropin_d4_2125bpw`** (`D₄/4D₄+H64`, `0 B` LUT) | **`85`** | **`1/20` (`0` ULP) / `3.64×` / `1.0000` / `0.2322%` / `0.9801%`** | **`1/20` (`0` ULP) / `4.00×` / `1.0000` / `0.2133%` / `1.1621%`** | **`PASS_GO_MERGE_SLQW_V4`** |
| **`Q5_dropin_e8_4125bpw`** (`E₈/16E₈+H64`) | **`165`** | **`1/20` (`0` ULP) / `3.64×` / `1.0000` / `0.1135%` / `0.8960%`** | **`1/20` (`0` ULP) / `4.00×` / `1.0000` / `0.1069%` / `1.0636%`** | **`PASS_GO_MERGE_SLQW_V4`** |

**Multi-Context Scaling Check (Held-Out Seed `10`, `T ∈ {1024, 2048, 4096}`):**
- `T=1024` (`256` blk, `K=32`): `Q0 BF16` `4/20` sets → `Q1/Q5` **`1/20`**, `D₄` `9.63 dB` vs `Z¹` `8.30 dB`, `Q5-D4` `3.00×` scans, `100%` recall, `1.47%` L2 vs `Q0`.
- `T=2048` (`512` blk, `K=48`): `Q0 BF16` `2/20` sets → `Q1/Q5` **`1/20`**, `D₄` `9.68 dB` vs `Z¹` `7.49 dB`, `Q5-D4` `1.50×` scans, `100%` recall, `0.303%` L2 vs `Q0`.
- `T=4096` (`1024` blk, `K=64`): `Q0 BF16` `3/20` sets → `Q1/Q5` **`1/20`**, `D₄` `9.55 dB` vs `Z¹` `7.43 dB`, `Q5-D4` `3.43×` scans, `100%` recall, `0.182%` L2 vs `Q0`.
*(Note: L2 error vs `Q0` actually **improves** as context scales from `1K → 4K` [`1.47% → 0.30% → 0.18%`] because sparse selection stabilizes on high-contrast needles!)*

---

## 4. Clean `.slqw v4` (`siliqwen4_runtime.py`) Drop-In Integration Spec

Aligning directly with `siliqwen4-forge`'s `QSAIndexerConfig` & `QSAIndexerBackend` (`siliqwen/siliqwen4_runtime.py:L879-990`, commit `71b4ad73`), four clean surgical upgrades wire `Q5` into production `.slqw v4` (`B2 Pro`) with **zero retraining**:

1. **Exact Upstream Block-4 Compression (`QSAIndexer` + Cache):**
   - Replace per-token `k_layernorm(ik)` (`L1180`) with a constant `3`-token rolling BF16 tail buffer (`7,680 B` across `10L`): every `4` tokens, compute `k_pool = mean(tail_4.float(), dim=0).to(bf16)` → `k_layernorm(k_pool)` → `apply_rope_64(pos=4*b)` → `H64 ⊕ H64` → pack into **`D₄/4D₄` (`34 B / block` = `85 B/tok`, default for `128K` `B2 Pro`)** or **`E₈/16E₈` (`66 B / block` = `165 B/tok`, ultra-low-error `0.11%` L2 mode)**.
2. **Hadamard-Domain `DetReduce-Core Fix A` Weight-Free `ReLU` Top-512 Scoring:**
   - Replace `mean(dim=1)` soft bias (`+0.01 * idx_score`) with Qwen4's exact hard Top-512 block mask (`<= 2,051` tokens): apply `H64 ⊕ H64` once to `q_rot` (`4 × 128`), run per-query `ceil_pow2` + unified `Q_safe = safe_radix_shift(q_amax * k_amax, 512)` `int64` inner product directly against dequantized Hadamard-domain block keys, exact integer `max(0, dot_i64)` head sum across `4` heads, and canonical `(-score_i64, block_idx)` Top-512 tie-break (**`0` ULP, `1/20` invariance, zero host-sync tie loop!**).
3. **Pre-RoPE Normalized `D³-EMA` Adaptive Scan Cache (`Q3` Hardened Against Noise Wall):**
   - Compute `M₃[t] = ||Δ³ q̄_pre[t]||_2` on **pre-RoPE `q_layernorm` queries** (`EMA α = 0.5`), NOT post-RoPE `q_rot`!
   - Guard against the proven `[1, 2, 6, 20, 70]` high-noise saturation wall using **running-quantile / relative threshold** `M₃[t] > κ · EMA_slow(M₃)` (with `max_stale = 16` safety ceiling and `O(1)` incremental scoring of newly completed local blocks on cache hits).
4. **Opt-In Distractor Defense (`Q4c` / `Q4d`) — Strictly Gated:**
   - **Never enable zero-shot `Q4a` (Snowflake `β=0.55`) or `Q4b` (uncalibrated `Cataglyphis`)** on frozen pretrained weights (both hurt standard L2!).
   - Expose `asym_bg_lambda: float = 0.0` (opt-in `Q4c` `O(1)` streaming unit-centroid projection triggered only when query-centroid cosine exceeds a high distractor-collision threshold) and reserve `Q4d` (`7`-scalar tiny adapter) strictly as an optional `< 2 min` Brev `sm_120a` micro-calibration add-on.
   - **Next Brev `sm_120a` Gate:** On real `Qwen/Qwen4-35B-A3B` weights during the `EXP-SILIQWEN4-8GB-BANKAI` build, validate `Q5-D4-2b` (`85 B/tok`) vs `Q5-E8-4b` (`165 B/tok`) vs `FP8` comp-4 (`320 B/tok`) on `32K/64K/128K` live Needle-in-a-Haystack (`>= 95%` needle accuracy, `< 1%` attention L2, `3×` greedy `0`-ULP determinism).

---

## 5. Reproducibility, Provenance & Hygiene Receipts

| Artifact (Repo-Relative) | SHA-256 | Role |
| :--- | :--- | :--- |
| `scratch/PREREG_QWEN4_QSA_INDEXER.json` | `e1ca229b1f99f08026462e0b5a116b77afe6db5320b1f3b60a40c9348338a2b0` | Pre-run `SOP-12` preregistration lock |
| `scratch/probe_qwen4_qsa_indexer.py` | `a883763dda4c6d59f6d0d64f96dcab26f28b1591bbf34e2bf10a61abc42c6110` | Exact oracle + `11/11` R5 + 15-seed `Q0..Q5` probe (`0` asserts) |
| `scratch/qwen4_qsa_indexer_results.json` | `6a5046150d8ef7e51d4d104f9923a3eed54200fff60ad2b50d067e153372762a` | Canonical `3× -I` verified output (`payload_sha256: 07f5edcbc72b74aa86da2df074df7bbd5cf3d997af65bfcbb7ff5f54bf132635`) |

- **Exact Repro Command (`3× -I` Bit-Exact):**
  ```bash
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 \
    $HOME/.venvs/aletheia-gpu/bin/python3 -I -B $HOME/Projects/expedition/scratch/probe_qwen4_qsa_indexer.py --self-test
  CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 \
    $HOME/.venvs/aletheia-gpu/bin/python3 -I -B $HOME/Projects/expedition/scratch/probe_qwen4_qsa_indexer.py
  ```
- **Hygiene & Governance Verification:** `3× -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) stdout `8d67bb6b...` & JSON `6a504615...` bit-exact; `11/11` R5 fault controls PASS; `0` bare `assert`s; `WEIGHTS=0`; `PYCACHE=0`; `H4` compliant; `aletheia audit-check --safety-scan --include-host-hygiene` verified `PASS`.
