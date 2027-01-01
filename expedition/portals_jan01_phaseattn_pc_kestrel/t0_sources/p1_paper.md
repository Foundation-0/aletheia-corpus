# PhaseAttn v4.0: Co-Rotating Pre-RoPE Gauge Framing, `PhaseLoRA` 1-Bit $E_8$ Adaptation, Shared-Carrier Swarm Memory, and Native `llama.cpp` Vulkan Execution

**James Jackson**
*Independent Systems & Applied Mathematics Research*
Repository: `https://github.com/jacksonjp0311-gif/phase-attn` | Live WebGPU Demo: `https://jacksonjp0311-gif.github.io/phase-attn/`

---

## Abstract

Long-context autoregressive Transformer inference and deep multi-turn autonomous agents are fundamentally bottlenecked by Key-Value (KV) cache memory capacity and DRAM bandwidth. Across three independent open-weight Transformer families (`Qwen4-35B-A3B` hybrid `qwen4exp`, `Qwen2.5-1.5B/7B`, and `LlamaForCausalLM` `SmolLM2-1.7B`), we establish a universal geometric cause: **57% to 81.7% of total RoPE Key energy is a stationary Pre-RoPE complex carrier wave** $\mu_m^{\text{pre}} e^{i\theta_m t}$ whose orbital spin inflates high-frequency variance by **3.61x to 8.45x**.

We present **PhaseAttn v4.0**, uniting five mechanisms backed by **7 cross-language Python + Rust SHA-256 receipts**: (1) Co-Rotating Pre-RoPE Gauge unwinding & the Exact NoPE Softmax-Invariant Mean Subtraction Theorem (`cos=1.0`, `rel_l2=7.46e-07`), (2) native zero-shmem `llama.cpp` Vulkan KV formats (`phase_q3`, `phase_q2`, analytical Conway-Sloane `phase_e8`) with QSA Indexer protection, (3) **16-turn unconstrained deep agentic tool-calling verification** (`16/16` strict XML + `<tool_call>` + `7/7` JSON + `22/22` cross-turn hops at `1.69 bpe`, `9.48x` cut, where stock `q2_0` melts down on Turn 4), (4) **Native PEFT / GGUF `--lora` compatibility + Self-Distilled `PhaseLoRA-E8`** (cutting blind `1.00 bpe` `WikiText-2` test PPL drift `3.88x` from `12.224 -> 11.039` in 4.8 min, beating 2-bit KIVI `12.725` at `12x` cut!), and (5) **Shared-Carrier Hippocampal Swarm Memory (`.phasepkt` + KV-Invariant `Q/O/MLP` Skill LoRAs)** enabling zero-re-prefill memory handoff (`8.22x` wire cut, `0.0e+00` K/V write diff, `9/10` recall).

---

## 1. Introduction and The Post-RoPE Frame Paradox

In modern decoder-only LLMs using Grouped-Query Attention (GQA), hybrid SSM-Attention (`Qwen4`), and Rotary Position Embeddings (RoPE), KV-cache footprint scales linearly with context length and rapidly overtakes model weights beyond 32K to 1M tokens (`25.00 GB` at 1M tokens for `Qwen4-35B-A3B` in FP16). Two zero-retraining compression families exist:
1. **Token Eviction** (StreamingLLM, H2O, SnapKV): deletes tokens using past attention weights. In query-agnostic archival workloads where compression precedes future questions, blind tests (`X4`) confirm `H2O (0/5)`, `SnapKV-blind (0/5)`, and `StreamingLLM (1/5)` lose facts irreversibly.
2. **Low-Bit KV Quantization** (KIVI, stock `q2_0`): keeps all tokens but quantizes Post-RoPE Keys directly in Cartesian coordinates, suffering precision collapse at 1.0 to 2.25 bpe.

Each RoPE pair $z_m^{\text{post}}(t) = e^{i\theta_m t} z_m^{\text{pre}}(t)$ spins a strong static Pre-RoPE channel bias $\mu_m^{\text{pre}}$ around a circle of radius $|\mu_m^{\text{pre}}|$. Quantizing the spinning ring wastes dynamic range on known positional rotation.

---

## 2. The Mathematical Laws of PhaseAttn

### Law 1: Co-Rotating Pre-RoPE Gauge Frame & Exact NoPE Mean Subtraction Theorem
Unwinding split-half RoPE yields $z_m^{\text{pre}}(t) = e^{-i\theta_m t} z_m^{\text{post}}(t)$ and zero-mean modulation $\delta z_m(t) = z_m^{\text{pre}}(t) - \mu_m^{\text{pre}}$, separating 57%-82% of Key energy into an exact FP16 carrier (`< 0.02 bpe`). On Partial-RoPE models such as `Qwen4-35B-A3B` (`64` IMRoPE + `192` NoPE), any static mean $\mu_{\text{NoPE}}$ added uniformly across tokens $j$ produces a constant shift $Q_{\text{NoPE}} \cdot \mu_{\text{NoPE}}$ inside $\operatorname{softmax}$ that **cancels identically**, verified on real `Qwen4-35B-A3B` tensors to **`out_cos = 1.00000000`**, **`rel_l2 = 7.46e-07`**, and **`attn_kl = 1.54e-09`**.

| Model (Real Weights) | Band / Tensor | Variance Cut | Static Carrier Energy |
|---|---|---|---|
| `Qwen4-35B-A3B` (10 Full-Attn Layers, `hd=256`) | RoPE Hi / Mid `[0..63]` | **4.59x** (8.45x L3) / **3.01x** | 57.2% |
| `Qwen4-35B-A3B` (10 Full-Attn Layers) | Value (`V`) / QSA Indexer | Cross-article cos `0.905` | **35.7%** (54.7% L19) / **40.8%** |
| `Qwen2.5-7B-Instruct` (`33,083` tok live GPU) | Hi `[0..15]` / Mid `[16..47]` | **4.14x** / **3.86x** | 72.5% |
| `Qwen2.5-1.5B-Instruct` (28 Layers, `hd=128`) | Hi `[0..15]` / Mid `[16..47]` | **4.01x** / **1.88x** | 70.6% |
| `Llama` (`SmolLM2-1.7B`, `hd=64, theta=130K`) | Hi / Mid | **3.61x** / **2.57x** | 70.8% - 81.7% |

### Law 2: Spectral Water-Filling, Static $\|W_O\|$ Equalization, Orthogonal `RH128`, & Identity A/B
Scaling Keys by $w_K = \sigma_K^{-0.25}$, scaling Values by static `o_proj.weight` column norms $\|W_O[:, c]\|_2$ (`0.0 ms` runtime cost), and mixing via orthogonal `RH128` yields isotropic $\mathcal{N}(0, I_d)$ residuals. **Identity A (Deferred Value Unmixing)** factors the inverse linear map outside the softmax sum (`1` inverse transform per head instead of `T`, cutting 99.999% of Value ALU, plus exact deferred Value carrier restoration `out += mu_V`). **Identity B (Split RoPE/NoPE Query-LUT)** precomputes a `48 x 256` Query-Codebook table for Qwen4's 75% NoPE dims, replacing per-token FWHT and trig with L1 LUT additions.

### Law 3 & 4: Spherical Lattice VQ, Native `llama.cpp` Kernels, Asymmetric $R_K > R_V$, & QSA Protection
- **Hugging Face / WebGPU:** `VQ4D-256` (`2.00 bpe`, `+0.75 dB` over 1D 2-bit), `VQ4D-64` (`1.50 bpe`), and `E8-256` (`1.00 bpe`, `+0.58 dB` over 1D 1-bit).
- **Native `llama.cpp` Vulkan (`llamacpp/phaseattn_llamacpp_vulkan_1579b0254.patch`):** Zero-shared-memory `phase_q3` (`3.25 bpe`, `4.92x`, 8-level optimal Gaussian Lloyd-Max + LSQ scale), `phase_q2` (`2.25 bpe`, `7.11x`, 4-level optimal Gaussian Lloyd-Max + LSQ scale), and `phase_e8` (`1.125 bpe`, `14.22x`, exact 240-root $E_8$ Gosset lattice via $O(8)$ Conway-Sloane encoder + zero-shmem analytical decoder), with Block-64 Partial-RoPE subspace decoupling and automatic QSA Indexer protection (`mem_idx` floored at `q8_0`/`q4_0`/`phase_q3`, preventing the 2-bit/1-bit pool recall drop `92.7% -> 76.9% -> 55.8%`).

---

## 3. Native `llama.cpp` Vulkan Verification on Real `Qwen4-35B-A3B` (`30.63 GiB`)

All runs executed natively on **AMD Radeon 8060S (Vulkan 1.4, RDNA 3.5, `KHR_coopmat`, `int_dot`)** using unmodified `Qwen4-35B-A3B-CORTEX-v2-Q4_K_M` (`1,048,576` context). Zero-leakage `mu_V` (`20,608` bytes) was calibrated on 507 independent non-WikiText tokens.

### 3.1 Real `WikiText-2` (`32,768` Tokens), `32K`/`128K` 5-Needle Recall, & `llama-bench` Speed

| Method (`-ctk / -ctv`) | Main BPE (Cut) | WikiText-2 PPL (Delta) | 32K Recall | 128K Recall (Gen t/s) | `tg64@128K` | 1M Total KV+Idx (Gen) |
|---|---:|---:|---:|---:|---:|---:|
| Stock `f16 / f16` | 16.00 (1.00x) | 6.6228 (+0.000) | 5/5 (40.7) | 5/5 (31.8 t/s) | 33.27 t/s | 25.00 GB (40.7 t/s) |
| Stock `q4_0 / q4_0` | 4.50 (3.56x) | 6.6267 (+0.004) | 5/5 (41.3) | - | 21.63 t/s | 7.03 GB (38.7 t/s) |
| Stock `iq4_nl / iq4_nl` | 4.50 (3.56x) | 6.6359 (+0.013) | - | - | - | - |
| Stock `q2_0` naive | 2.25 (7.11x) | 7.6115 (+0.989) | 4/5 FAIL | - | - | - |
| **`phase_q3 / phase_q3`** (`0-cal`) | **3.25 (4.92x)** | **6.6291 (+0.006)** | **5/5 (35.9)** | **5/5 (21.0\*)** | **34.82 t/s** | **5.08 GB** (`42.3 t/s`) |
| **`phase_q3 / phase_q2`** (`0-cal`) | **2.75 (5.82x)** | **6.6984 (+0.076)** | - | - | - | - |
| **`phase_q2 / phase_q2`** (`+mu_V`) | **2.25 (7.11x)** | **6.7559 (+0.133)** | **5/5 (36.1)** | **5/5 (37.3 t/s, +17.3%)** | **36.24 t/s** | **4.22 GB** (`38.0 t/s`) |
| **`phase_q2 / phase_e8`** (`0-cal`) | **1.69 (9.48x)** | **7.0345 (+0.412)** | **5/5 (34.2)** | **5/5 (37.2 t/s, +17.0%)** | **36.45 t/s** | **3.52 GB** (`36.5 t/s`) |
| **`phase_e8 / phase_e8`** (`+mu_V`) | **1.125 (14.22x)** | **7.6585 (+1.036)** | **5/5 (33.5)** | - | - | **2.81 GB** (`42.3 t/s`) |

### 3.2 Live 16-Turn Unconstrained Deep Agentic Tool-Calling (`~42K` Context, Zero GBNF Grammar)
Across a 16-turn autonomous security incident audit (`89.1%` live `cache_prompt` KV reuse, `7` strict RFC-8259 JSON payloads, `22` cross-turn multi-hop artifacts buried 5-15 turns earlier, autoregressive raw assistant history appended each turn):
- **`stock_f16` & `stock_q4_0`:** `16/16` XML + `<tool_call>`, `7/7` JSON, `16/16` exact args, `22/22` hops.
- **`stock_q2_0_naive` (`2.25b`):** **Turn 4 meltdown** (`4/16` XML, `0/7` JSON, `0/22` hops; drifted into `<invoke>` / DeepSeek `<｜DSML｜invoke>`).
- **`phase_q3` (`3.25b`, `4.92x`, 0-cal), `phase_q2 + mu_V` (`2.25b`, `7.11x`), AND `phase_q2 / phase_e8` (`1.69b`, `9.48x`, 0-cal):** ALL hit **`16/16` XML+`<tool_call>`, `7/7` JSON, `16/16` exact args, `22/22` cross-turn hops** (`phase_q2` zero-calib hit `15/16` with 1 duplicate valid call on Turn 10, `7/7` JSON, `22/22` hops).
- **Verified Key Floor (`phase_e8 / phase_e8`, `1.125b`):** Degrades to `10/16` XML, `2/7` JSON, `4/16` args, `3/22` hops, confirming that strict agentic syntax requires Keys `>= 2.25b` while Values safely drop to `1.125b` $E_8$ lattice.

### 3.3 `PhaseLoRA-E8`, Native PEFT/GGUF LoRA, & Hippocampal Swarm Memory (`.phasepkt`)
- **Two-Chunk Self-Distilled `PhaseLoRA-E8` (`r=16`, `0.282%` params, `4.8 min` GPU on `WikiText-2` train only):** Slashes blind `WikiText-2` test PPL at `1.00 bpe` (`12.0x` cut) from `12.2236 -> 11.0386` (`+0.412` vs BF16 `10.6264`, **`3.88x` cleaner** than zero-train `E8`, beating 2-bit KIVI `12.725` by `1.69` PPL!) and cuts blind 10-needle continuation PPL `18.235 -> 16.295` (modest `0/10 -> 1/10` verbatim 1-bit recall).
- **Native Third-Party LoRA (`9mark9/fin-lora-news-qwen2.5-1.5b`):** Exact $O(r \cdot d)$ unmerged PEFT $\|W_O + \Delta W_O\|$ equalization matches merged weights to `1.14e-04` (`phase-2bit = 11.319` vs BF16 `11.078`), and exported `35.24 MB` GGUF runs cleanly in `llama.cpp --lora` (`f16 = 8.907`, `q8_k / phase_q3_v = 9.121`). On non-QK-Norm `k_proj.bias` models like `Qwen2.5-1.5B`, even upstream `llama.cpp` `q4_0` Keys explode (`4,465` PPL), highlighting why Python `PhaseAttnCache` carrier subtraction (`10.84` PPL) or QK-Norm (`Qwen4-35B`) is decisive.
- **Shared-Carrier Hippocampal Swarm Memory (`.phasepkt`):** Agent A serializes `phase-1.5bit-asym` cache into a SHA-256 `.phasepkt` (`4.61 MB` vs `37.88 MB` BF16 = `8.22x` wire cut). Agent B running a trained distinct KV-Invariant `Q/O/MLP` Skill LoRA (`0.0e+00` K/V write diff) loads `.phasepkt` with **`0` re-prefill tokens** and matches fresh-prefill recall (`9/10`, `0.0244` NLL, `14.03` PPL), whereas a K/V-mutating LoRA (`fin-lora`) suffers Layer-0 Value cosine drop to `0.8761`.

---

## 4. Multi-Scale Hugging Face (`33K` GPU, `Llama` + `Qwen` `WikiText-2`) & `PhaseAttn-Flash` v2.0

### 4.1 Live Radeon 8060S GPU `Qwen2.5-7B-Instruct` (`4,350` to `33,083` Tokens)
As context grows from `863` -> `33,083` tokens, mid-frequency RoPE bands complete full $2\pi$ orbits, amplifying Mid-Freq Gauge Cut monotonically (`1.77x -> 2.29x -> 2.67x -> 3.19x -> 3.86x`). At **`33,083` tokens** (`1,809 MB` BF16), KIVI 2-bit collapses (`0/10`, `20,428.17` PPL), while **`phase-2bit` (`241 MB`, `7.50x`) holds `10/10` (`11.14` PPL)** and **`phase-1.5bit-asym` (`185 MB`, `9.79x`) holds `9/10` (`0.018` NLL, `12.27` PPL)**.

### 4.2 `PhaseAttn-Flash` v2.0 Bare-Metal Speedup Over Full FP16 (`AMD Radeon 8060S`)
- **32K tokens (`64.0 MB` -> `6.5 MB`, `9.85x`):** **`0.107 ms` (`627.1 GB/s` eff)** vs FP16 `0.430 ms` (`156.2 GB/s`) = **`4.01x` faster**.
- **128K tokens (`256.0 MB` -> `26.0 MB`, `9.85x`):** **`0.468 ms` (`573.0 GB/s` eff)** vs FP16 `1.555 ms` (`172.7 GB/s`) = **`3.32x` faster**.

### 4.3 Cross-Family Public `WikiText-2` (`Llama` + `Qwen`) & `1.5B`/`7B` Ablations
- **`Llama` (`SmolLM2-1.7B`, `hd=64`):** BF16 `10.468`, KIVI 2-bit `14.391`, **`phase-2bit` `12.075`**, **`phase-1bit-e8` (`11.0x`) `12.657`** (beats KIVI 2-bit!).
- **`Qwen2.5-1.5B` (`hd=128`):** BF16 `10.623`, KIVI 2-bit `12.725`, **`phase-2bit` `10.843` (`9.55x` cleaner)**, **`phase-1.5bit-asym` `11.039`**, **`phase-1bit-e8` (`12.0x`) `12.169`** (beats KIVI 2-bit!).
- **`Qwen2.5-1.5B` 10-Needle (`1,321` tok):** `phase-2bit` (`10/10`, `12.74` PPL) & `phase-1.5bit-asym` (`10/10`, `14.09` PPL) beat KIVI 2-bit (`5/10`, `16.55` PPL). On `Qwen2.5-7B`, `phase-1bit-e8` cuts Answer NLL `26.5x` over 1-bit KIVI (`0.425` vs `11.271`).

---

## 5. Honest Falsifications (`X1` - `X4`), Scope Notes, and Conclusion

- **`X1` (Cross-Head Ultrasound SLSC):** Failed (`0/3` recall, `0.63` AUROC) because trained heads are near-orthogonal (`CF = 0.0815` vs `1/12`).
- **`X2` (Local `avg_pool(9)` Spike Filter):** Erased adjacent passkey digits (`"749218"`).
- **`X3` (Single-Pass Logit-Lens Gate):** Scored `0.50-0.61` AUROC vs `0.8485` for plain softmax entropy.
- **`X4` (Query-Agnostic Token Eviction):** H2O (`0/5`), SnapKV-blind (`0/5`), StreamingLLM (`1/5`) failed irreversibly on buried facts.
- **Transparent Scope Notes:** (1) On `Qwen4-35B-A3B`, QSA `mem_idx` must stay at `>= 3.25b` (`phase_q3`/`q4_0`/`q8_0`) to preserve sparse pool recall; (2) zero-calibration `phase_q2/e8` (`7.0345`) slightly beats `+mu_V` (`7.0677`), while `+mu_V` improves `phase_q2` (`6.7707 -> 6.7559`); (3) asymmetric `K2/V1-E8` targets `hd >= 128` GQA models rather than `hd=64` MHA.

**Conclusion:** `PhaseAttn v4.0` proves across real `Qwen4-35B-A3B`, `Qwen2.5`, and `Llama` that Co-Rotating Pre-RoPE Gauge framing, optimal Gaussian & $E_8$ lattices, `PhaseLoRA` self-distillation, and `.phasepkt` KV-invariant swarm memory unlock **1M-context 35B inference in `2.81-5.08 GB`, `16/16` unconstrained 16-turn agentic tool calling at `9.5x` KV compression, `11.04` PPL at `1.00 bpe` (`12x` cut), and `8.22x` zero-re-prefill multi-agent memory handoff**. All code, the 23-file `llama.cpp` patch, 15 unit tests, and 7 cross-language SHA-256 receipts are MIT open-source.
