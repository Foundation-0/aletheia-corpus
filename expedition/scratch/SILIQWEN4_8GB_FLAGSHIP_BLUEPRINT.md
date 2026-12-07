# `SiliQwen-4` 8GB Flagship Architecture & Exact Byte-Budget Blueprint (`Qwen/Qwen4-35B-A3B`)

- **Date (UTC):** `2026-12-04`
- **Upstream Model:** [`Qwen/Qwen4-35B-A3B`](https://huggingface.co/Qwen/Qwen4-35B-A3B) (`sha = 849378c8db0d4537b7c6731738147378729d8920`, `Apache-2.0`, `4,236` likes, `1,466` tensors, `56,823,261,843` total parameters, `113,646,523,896 B` / `105.8416 GiB` raw)
- **Verification Oracle:** [`verify_qwen4_8gb_budget.py`]($HOME/Projects/expedition/scratch/verify_qwen4_8gb_budget.py) (`3x -I` bit-exact across `-I -B`, `-I -O -B`, `-I -B -W error`, `0` bare `assert`s, `8/8` R5 negative controls PASS, pure `int`/`fractions.Fraction` arithmetic; verified JSON output `$HOME/Projects/expedition/scratch/qwen4_8gb_budget_verified.json`)
- **Guardrails:** `WEIGHTS=0` locally (only HF JSON metadata + safetensors JSON headers fetched; `0` weight bytes on local disk), CPU-only (`CUDA_VISIBLE_DEVICES=""`), `PYTHONDONTWRITEBYTECODE=1`, hard `H4` zero-Claude rule, `$0.00` cloud spend in this scout turn, zero secrets logged.

---

## 0. Executive Go/No-Go Decision: Standard-Stack vs. BANKAI Full-Stack

### **RECOMMENDATION: GO STRAIGHT TO BANKAI FULL-STACK `SiliQwen-4` (Skip Standard-Stack as a Shipped Flagship)**

Exact integer accounting over all `1,466` tensors of `Qwen/Qwen4-35B-A3B` proves an **unbreakable 8 GiB VRAM obstruction** for standard-stack quantization:

1. **Exact `>= 2.000 bpw` 100%-GPU Impossibility Theorem:** The `40` layers × `256` routed MoE experts hold **exact `30 × 2^30 = 32,212,254,720` parameters** (`60.0000 GiB` BF16). Even at **`2.0000 bpw` with zero scale overhead**, routed experts alone require **`8,053,063,680 B` = exact `7.5000 GiB`**. Adding dense GPU weights (`1.14–1.42 GiB`), CUDA runtime + scratch (`~0.32 GiB`), and `32K–64K` KV + GDN state (`0.28–0.49 GiB`) yields **`>= 9.29 GiB` > `8.00 GiB` VRAM**. **No uniform `>= 2.0 bpw` quantization of all 256 experts can ever fit 100%-GPU inside 8 GiB VRAM.**
2. **Zero Published Community GGUFs Fit 100% on 8 GiB VRAM:** Inspecting live `unsloth/Qwen4-35B-A3B-GGUF`, the smallest shard 1 (`UD-IQ1_S-00001-of-00002.gguf`) is **`9.0823 GiB` (`9,752,076,384 B`)** — overflowing `8 GiB` VRAM by **`+1,108.30 MiB`** before allocating a single byte of KV cache or CUDA context (plus `10.7291 GiB` for the Layer-2 PLE shard 2).
3. **Standard `transformers` `siliquant-hf-v1` Overflows 8 GiB by `6.5–12.8 GiB`:** Our existing `A_16` `siliquant-hf-v1` format requires **`19.7168 GiB`** (`4.5 bpw`) or **`13.7760 GiB`** (`3.0 bpw`) for the non-PLE core.
4. **Custom Stripped Standard `llama.cpp` (`S1` / `S2`) Hits a Quality-or-Speed Wall:**
   - **Option S1 (`llama.cpp` stripped `IQ1_S` `1.5625 bpw` + CPU-PLE/Embed):** Barely squeezes into **`7.0947 GiB`** GPU weights (`7.9053 GiB` @ `64K` -> only `97.01 MiB` spare VRAM, risking OOM under a desktop display compositor) using naive `IQ1_S` with **zero `PostTrain-KN` (`5.52M G_diag`)**, **zero `D^3`-cancelling spherical-design lattices (`D4/E8/BW16`)**, and **zero offline `GL(128)^16` PLE preconditioning**.
   - **Option S2 (`llama.cpp` Hybrid `IQ3_XXS` `3.0625 bpw`, `128/256` VRAM + `128/256` RAM):** Uniform layer-wise `-ot` offload leaves half of all active routed experts on host RAM (`183.75 MiB/tok`), throttling decode to **`36.8–62.3 tok/s`** (matching live community RTX 3070 Ti 8GB reports of `41–49 tok/s`), while `UD-Q3_K_XL` (`28.76 GiB` total) risks OOM on `31 GiB` host machines.

### **BANKAI Dual-SKU Strategy (Built Together in ONE `< $8.00` Brev `sm_120a` Run)**

Instead of spending engineering cycles shipping a crippled `IQ1_S` GGUF, we go straight to **BANKAI Full-Stack `SiliQwen-4`** (`Moissanite-Labs/siliqwen` `.slqw v4` bare-metal engine targeting local `RTX 3080 8GB sm_86` + `31 GiB` RAM and Blackwell `sm_120a`), emitting **two complementary 8 GiB SKUs** (plus a `31 GiB` RAM 4-bit hybrid bonus SKU) from the **exact same `PostTrain-KN`-equilibrated BF16 checkpoint**:

| SKU / Target | Routed MoE (`32.212B`) Codec & Residency | GPU Weights (`GiB`) | Total VRAM @ `32K` / `64K` (`GiB`) | Host RAM (`GiB`) | Est. RTX 3080 8GB Decode (`tok/s`) | Promotion Gate |
| :--- | :--- | ---: | ---: | ---: | ---: | :--- |
| **`B1` `SiliQwen-4-8GB-Pure`** *(100%-GPU Speed Apex)* | **`D4/4D4* + H64` `1.5625 bpw`** (`256/256` in VRAM, `0` PCIe misses, `0 B` LUT, exact `D^3=0`) | **`6.9941`** | **`7.5899` / `7.8047`** (`+420 / +200 MiB` free) | **`10.3234`** *(fits 16G & 31G!)* | **`151.4–189.2`** (`252.3` roofline) | Ship if held-out `Delta_NLL <= +0.08` vs BF16 & coding/multilingual PASS |
| **`B2` `SiliQwen-4-8GB-Pro`** *(Quality-Apex Fail-Safe)* | **`D4/4D4 + H64` `2.1250 bpw`** (`184/256` = `71.9%` Zipf-Hot in VRAM + `72/256` Pinned RAM) | **`6.8623`** | **`7.4580` / `7.6729`** (`+555 / +335 MiB` free) | **`12.5646`** *(fits 16G & 31G!)* | **`98.7–184.2`** (`245.6` overlap roofline) | **Automatic flagship if `B1` trips quality gate**; ship alongside `B1` if both pass |
| **`B2-Max` `SiliQwen-4-8GB-4bit`** *(31G RAM Near-Lossless)* | **`E8 + H64` `4.1250 bpw`** (`96/256` = `37.5%` Zipf-Hot in VRAM + `160/256` Pinned RAM) | **`6.9355`** | **`7.5313` / `7.7461`** (`+480 / +260 MiB` free) | **`19.9914`** *(fits 31G cleanly!)* | **`38.2–66.1`** (`88.1` overlap / `119.1` RAM) | Near-lossless `4.125 bpw` reference arm for `31 GiB+` hosts |

> **Baseline Control Discipline:** On Brev we still benchmark `llama.cpp` `IQ1_S` / `IQ3_XXS` (`~10 min` wall time, `< $0.80`) strictly as an **empirical apples-to-apples baseline table** inside the SiliQwen-4 model card, without wasting build cycles packaging a standard GGUF flagship.

---

## 1. Live Hugging Face & Ecosystem Recon (`2026-12-04`, `WEIGHTS=0`)

### 1.1 Official Release Provenance (`Qwen` Organization)
- **Primary Model:** `Qwen/Qwen4-35B-A3B` (`createdAt: 2026-12-03T02:45:46Z`, `lastModified: 2026-12-04T04:11:15Z`, `sha: 849378c8db0d4537b7c6731738147378729d8920`, `4,236` likes, **`license: apache-2.0`**, `pipeline_tag: image-text-to-text`, `33` safetensors shards totaling `113,646,722,552 B` on disk / `113,646,523,896 B` raw tensor payload).
- **Official Sibling Release (`SOP-10`/`SOP-18`):** `Qwen/Qwen4-35B-A3B-FP8` (`createdAt: 2026-12-03T02:46:44Z`, `431` likes, `apache-2.0`, block-`[128, 128]` dynamic FP8). Crucially, inspecting its live `config.json` reveals `modules_to_convert: ["ple.ple_embedding.ngram_embedding"]` while keeping **Vision (`model.visual.*`) and MTP (`mtp.*`) in `modules_to_not_convert`** — directly validating our architectural choice to quantize the `38.15 GiB` PLE table aggressively while protecting sensitive non-MoE blocks.
- **Tokenizer & Thinking Interface:** Requires `transformers >= 5.26.0.dev0` and `trust_remote_code=True` for the official `tiktoken`-backed `Qwen4Tokenizer` (`encoding_qwen4.py`, `tokenization_qwen4.py`, `tiktoken.model`, `bos_token_id = eos_token_id = 248044`, `vocab_size = 248,320`). A backward-compatible Jinja template ships under `tokenizer-compat/` (`chat_template.jinja`, `tokenizer.json`), with a documented caveat that control-token IDs can differ if not parsed identically. Native reasoning levels: `reasoning_effort in {xhigh, high, low, off}` + `preserve_thinking=True`.

### 1.2 Day-0 Ecosystem Support & Live Community 8GB Demand (`2026-12-04`)
Verified from live Hugging Face discussions (`Qwen/Qwen4-35B-A3B` & `unsloth/Qwen4-35B-A3B-GGUF`) and Tavily search:
- **Day-0 Inference Runtimes:** `transformers` (`5.26.0.dev0`), `llama.cpp` (PR `#33626` / `b12973`, `--moe-cache-mib`, `-ot`, `--ple` SSD/RAM offload), `Unsloth Desktop` (`unsloth/Qwen4-35B-A3B-GGUF`, `1,414` likes, 2-shard split putting the PLE n-gram table in shard 2), `vLLM` (native **`--kv-cache-dtype nvfp4`** — Qwen4 was **QAT-trained for NVFP4 KV cache**, cutting KV memory `~3.6x`!), `SGLang`, `TokenSpeed`, `MLX` / `oMLX` (`unsloth/Qwen4-35B-A3B-MLX-4bit`, `mlx-community/Qwen4-35B-A3B-3bit-text`), `RadixArk/Qwen4-35B-A3B-NVFP4` (`105` likes) & `Dflash2`, `LiteRT-LM`, Rust `cortiq` (`CMF` `q2tp` `15.6 GB` / `q4tp` `20.8 GB`), and `Tsotchke-Corporation/Selenite-Qwen4-35B-A3B-Clear` (lossless BF16 `BCTX` `69.43 GiB` archive — no serving runtime yet).
- **What 8 GiB Users Are Actually Demanding & Hitting Today:**
  1. **The "57B Surprise" (`#64`, unsloth `#18`/`#24`):** Users expected a 35B footprint and were shocked by the `38.15 GiB` Layer-2 PLE n-gram table. Offloading PLE to quantized RAM (`~10 GiB`) or NVMe mmap is mandatory for every consumer GPU.
  2. **Zero True 8 GiB 100%-GPU Quants (`unsloth` `#14`, `#23`, `#29`, `#30`):** Every published Unsloth GGUF exceeds `9.08 GiB` on shard 1. Users on `RTX 4060 8GB` (`#29`, Strata `q4_lite` + `UD-Q4_K_XL`), `RTX 3070 Ti 8GB + 32 GB RAM` (`#14`, `llama.cpp b12973` `UD-Q3_K_XL`, `41–49 tok/s`), and `RTX 5060 8GB` (`llama.cpp #33665`, `43.8 tok/s`) are forced into slow host-RAM expert streaming (`~40–50 tok/s`).
  3. **Ultra-Low-Bit Viability & Language-Mixing Sensitivity (`unsloth` `#16`, `#10`; `Qwen4` `#45`, `#70`):** Community coding tests (`#16`) saw surprisingly stable coding accuracy from `UD-IQ1_M` (`60/100`) to `UD-Q8_K_XL` (`64/100`), **but** multiple users (`#10`, `#45`, `#70`) flagged non-English / multilingual language-mixing regressions even at BF16/FP8/Q4. Therefore, **multilingual fidelity and tool-call `<tool_call>` wire parity MUST be first-class kill gates** in our Brev build!
  4. **Text-Only Stripping vs. Vision & MTP:** Stripping `vit_vision` (`0.8318 GiB` BF16) and `mtp_head` (`1.5993 GiB` BF16) saves **`2.4311 GiB` BF16** (`~1.0–1.5 GiB` quantized) for our primary 8 GiB text flagship; `mmproj` (ViT) can optionally ship as a cold sidecar loaded only on image/video turns (or run on CPU/GPU swap), while `MTP` is omitted from 8 GiB VRAM to maximize routed-expert residency and KV context.

---

## 2. Exact Integer Tensor Anatomy, `G_free` Symmetries & Cache Budgets

All counts below are verified to the single parameter and single byte by `verify_qwen4_8gb_budget.py` against all `33` live safetensors JSON headers, `model.safetensors.index.json`, and `hf_api_model.json` (`exact_match_hf_api_and_index = true`).

### 2.1 Complete Exact Partition of All `1,466` Tensors (`56,823,261,843` Params, `113,646,523,896 B`)

| Functional Tensor Group | Tensors | Exact Parameters | Raw Bytes (BF16/I64) | Raw `GiB` | Share | BANKAI 8 GiB Role & Rate |
| :--- | ---: | ---: | ---: | ---: | ---: | :--- |
| `moe_routed_experts` (`40L x 256E`) | `80` | `32,212,254,720` | `64,424,509,440` | `60.0000` | `56.69%` | **B1:** `D4/4D4*+H64` `1.5625 bpw` VRAM; **B2:** `D4/4D4+H64` `2.125 bpw` (`184` VRAM / `72` RAM) |
| `ple_ngram_table` (`L1`, `128` shards) | `128` | `20,480,458,752` | `40,960,917,504` | `38.1478` | `36.04%` | **CPU RAM** (offline `GL(128)^16 H128` + `E8` `4.125 bpw` = **`9.8350 GiB`**, `16` rows/tok) |
| `gdn_linear_attn_mat` (`30L` QKV/Z/O/a/b) | `150` | `1,010,565,120` | `2,021,130,240` | `1.8823` | `1.78%` | **GPU VRAM** (`E8+H64`/`BW16` `4.125 bpw`) |
| `gdn_linear_attn_small` (`30L` conv1d/norm/A/dt) | `120` | `988,800` | `1,977,600` | `0.0018` | `0.00%` | **GPU VRAM** (`FP32` exact, `3.77 MiB`) |
| `mtp_head` (`1L` QSA+MoE+HC) | `31` | `858,624,768` | `1,717,249,536` | `1.5993` | `1.51%` | **Stripped** for 8 GiB flagship (optional sidecar for `>=12 GiB` GPUs) |
| `lm_head` (`[248320, 2048]`, untied) | `1` | `508,559,360` | `1,017,118,720` | `0.9473` | `0.89%` | **GPU VRAM** (`E8+H64` `4.125 bpw` = `250.09 MiB`) |
| `embed_tokens` (`[248320, 2048]`, untied) | `1` | `508,559,360` | `1,017,118,720` | `0.9473` | `0.89%` | **CPU Pinned RAM** (`MXFP8 8.25 bpw` = **`0.4884 GiB`**, `1` row = `4 KiB/tok` H2D) |
| `vit_vision` (`27L` ViT) | `333` | `446,571,248` | `893,142,496` | `0.8318` | `0.79%` | **Stripped** in text flagship (optional cold `mmproj` sidecar) |
| `hyper_connection_mat` (`81` 4-stream HC) | `242` | `342,360,064` | `684,720,128` | `0.6377` | `0.60%` | **GPU VRAM** (`E8+H64` `4.125 bpw`) |
| `hyper_connection_norm` (`81` `hc_norm`) | `81` | `663,552` | `1,327,104` | `0.0012` | `0.00%` | **GPU VRAM** (`FP32` exact) |
| `qsa_full_attn_mat` (`10L` Q/K/V/O) | `40` | `272,629,760` | `545,259,520` | `0.5078` | `0.48%` | **GPU VRAM** (`E8+H64` `4.125 bpw`) |
| `qsa_full_attn_norm` (`10L` QK-norm) | `20` | `5,120` | `10,240` | `0.0000` | `0.00%` | **GPU VRAM** (`FP32` exact) |
| `moe_shared_expert_mat` (`40L` gate/up/down) | `120` | `125,829,120` | `251,658,240` | `0.2344` | `0.22%` | **GPU VRAM** (`E8+H64` `4.125 bpw`) |
| `moe_shared_expert_gate` (`40L` `[1, 2048]`) | `40` | `81,920` | `163,840` | `0.0002` | `0.00%` | **GPU VRAM** (`FP32` exact) |
| `ple_overhead_mat` (`L1` key/value proj) | `2` | `20,971,520` | `41,943,040` | `0.0391` | `0.04%` | **GPU VRAM** (`E8+H64` `4.125 bpw`; absorbs `GL(128)^16` inverse!) |
| `ple_overhead_small` (`L1` conv1d/norms + `35` I64) | `7` | `57,379` | `114,968` | `0.0001` | `0.00%` | **GPU VRAM** (`FP32` / `I64` exact) |
| `moe_router` (`40L` `[256, 2048]`) | `40` | `20,971,520` | `41,943,040` | `0.0391` | `0.04%` | **GPU VRAM** (**`MXFP8 8.25 bpw`**, protected!) |
| `qsa_indexer_mat` (`10L` `[640, 2048]`) | `10` | `13,107,200` | `26,214,400` | `0.0244` | `0.02%` | **GPU VRAM** (**`MXFP8 8.25 bpw`**, protected!) |
| `qsa_indexer_norm` (`10L` QK-layernorm) | `20` | `2,560` | `5,120` | `0.0000` | `0.00%` | **GPU VRAM** (`FP32` exact) |
| **GRAND TOTAL** | **`1,466`** | **`56,823,261,843`** | **`113,646,523,896`** | **`105.8416`** | **`100.00%`** | `56,823,261,808` BF16 + `35` I64 |

- **Exact Active Parameters / Token:** Active routed (`8/256`) = `1,006,632,960` (`1.007B`); Active core excl. `embed_tokens` & `lm_head` = **`2,814,866,595` (`2.815B`)**; Active GPU GEMV footprint (incl. `lm_head`, excl. CPU `embed_tokens` & CPU `PLE` `2,048` el lookup) = **`3,323,425,955` (`3.323B`)**; Active incl. both `embed_tokens` + `lm_head` = `3,831,985,315` (`3.832B`).

### 2.2 Exact `G_free` Gauge Symmetries & Algebraic `D4` Quotient Proof (`T2` + `T3`)
- **Exact Continuous Zero-Drift Gauge Group (`5,780,224` DOFs, `max |Delta f_0| = 0`):**
  1. **`G_diag` (`5,518,080` DOFs for `PostTrain-KN` equilibration before quantization):**
     - `moe_routed (W_u, W_d)`: `40 x 256 x 512 = 5,242,880`
     - `moe_shared (W_u, W_d)`: `40 x 512 = 20,480`
     - `gdn (in_proj_qkv, conv1d)`: `30 x 8,192 = 245,760`
     - `gdn (RMSNormGated, out_proj)`: `30 x 128 = 3,840`
     - `qsa (v_proj, o_proj)` GQA-coupled: `10 x 2 x 256 = 5,120`
  2. **Non-Abelian Offline PLE Gauge `G_PLE = GL(128)^16` (`262,144` DOFs):** Right-multiplying each of the `16` n-gram embedding heads (`128`-dim) by `M_h in GL(128)` (specifically `Kempf-Ness diag * H128`) and folding `M_h^-1` into `ple.key_proj` (`[8192, 2048]`) and `ple.value_proj` (`[2048, 2048]`) preconditions **`38.15 GiB` (`36.04%` of the checkpoint) 100% offline with ZERO runtime FWHT overhead!**
  3. **Two Verified Architectural Obstructions (Respect Fail-Closed!):**
     - `4`-stream elementwise-gated `Qwen4MoeTextGatedResidual` breaks offline global `O(2048)` residual rotation (QuaRot/SpinQuant) -> **`H64` FWHT on core linear projections MUST be applied online** ($O(d \log d)$ in registers).
     - QSA elementwise `sigmoid(gate)` before `o_proj` breaks non-abelian `GL(256)` down to GQA-coupled diagonal `G_diag`.
- **Exact Algebraic `D4` Low-Bit Spherical-Design Codecs (`verify_qwen4_8gb_budget.py`, pure `int`/`Fraction`):**
  - **`1.500 bpw` (`D4 / 4 D4*`):** Because `det(D4) = 2` and `det(4 D4*) = 4^4 * (1/2) = 128` with `4 D4* subset D4`, `[D4 : 4 D4*] = 64 = 2^6` exact cosets (**`6` bits per `4` weights = exact `1.500 bpw`**, `0 B` LUT, `10` decode ops/4 el). Adding a per-128 `FP8 E4M3` scale (`8/128 = 0.0625 bpw`) gives **`1.5625 bpw` exact** (`6,000.00 MiB` = `5.8594 GiB` for all `32.212B` routed experts!).
  - **`2.000 bpw` (`D4 / 4 D4`):** Exact `[D4 : 4 D4] = 4^4 = 256 = 2^8` cosets (**`8` bits per `4` weights = `1` byte per `4` weights**, `0 B` LUT). Adding a per-64 `E4M3` scale (`8/64 = 0.125 bpw`) gives **`2.1250 bpw` exact** (`7.9688 GiB` total; `5.7275 GiB` for `184/256` VRAM-pinned hot experts!).
  - **`D^3` Skewness Cancellation & `5`-Design Isotropy:** Both `D4` minimal shell (`24` roots, `norm^2=2`, `|W(F4)| = 1,152`) and 2nd shell (`24` vectors, `norm^2=4`) satisfy exact `max |sum v_i v_j v_k| = 0` (`D^3 = 0`) and exact `S^3` 5-design moments (`E[u_i^4] = 1/8`, `E[u_i^2 u_j^2] = 1/24`), proven in `T3` to capture `98.5%` of `E8+H64`'s total gain over `Z1` at `2.2x` fewer decode ops and `0 B` LUT.

### 2.3 Exact Recurrent GDN + QSA KV + QSA Indexer Cache Footprint (`B=1`, `4K..128K`)

Constant recurrent state (independent of sequence length up to `1,048,576`):
- `30L` GDN `FP32` recurrent state (`30 x 32 x 128 x 128 x 4 B`) = **`62,914,560 B` (`60.000 MiB`)**
- `30L` GDN `BF16` `conv1d` (`30 x 8192 x 4 x 2 B`) = **`1,966,080 B` (`1.875 MiB`)**
- `1L` PLE `BF16` dilated `conv1d` (`8192 x 9 x 2 B`) = **`147,456 B` (`0.141 MiB`)**
- **Total Constant Recurrent State = `65,028,096 B` (`62.016 MiB` = `0.0606 GiB`)**

| KV + Indexer Precision Mode (`10L` QSA: `10,240` KV el/tok + `1,280` Idx el/tok) | `B/tok` | `4K` (`MiB`) | `16K` (`MiB`) | `32K` (`MiB`) | `64K` (`MiB`) | `128K` (`MiB`) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: |
| `BF16` KV + `BF16` Idx (uncompressed) | `23,040` | `152.02` | `422.02` | `782.02` | `1,502.02` | `2,942.02` |
| `FP8` KV + `FP8` Idx (uncompressed) | `11,520` | `107.02` | `242.02` | `422.02` | `782.02` | `1,502.02` |
| **`NVFP4/Q4_0` KV (Qwen4 QAT-native!) + `FP8` Idx (uncompressed, conservative)** | **`7,040`** | **`89.52`** | **`172.02`** | **`282.02`** | **`502.02`** | **`942.02`** |
| `NVFP4/Q4_0` KV + `FP8` Idx (`4x` block-compressed) | `6,080` | `85.77` | `157.02` | `252.02` | `442.02` | `822.02` |

---

## 3. Complete 8 GiB VRAM + 31 GiB Host RAM Option Matrix (Exact Integer Proof)

All VRAM totals below include **`280 MiB` CUDA runtime context + `48 MiB` static P7 activation scratch (`328 MiB`) + `62.016 MiB` FP32 GDN/conv1d state + conservative uncompressed `NVFP4` KV / `FP8` Indexer** (`282.02 MiB` @ `32K`, `502.02 MiB` @ `64K`). RTX 3080 Laptop `8GB` roofline uses our measured **`357 GB/s`** D2D ceiling (`siliqwen` README; realistic `60–75%` HBM efficiency) and conservative `16 GB/s` PCIe / `45 GB/s` host RAM; Brev `sm_120a` uses `1,792 GB/s` GDDR7.

| Architecture Option | Routed `bpw` (VRAM / RAM Experts) | GPU Weights (`GiB`) | VRAM @ `32K` (`GiB` / Free `MiB`) | VRAM @ `64K` (`GiB` / Free `MiB`) | Host RAM (`GiB`) | Active GPU / CPU Read (`MiB/tok`) | RTX 3080 8GB Est. `tok/s` (Roofline) | Brev `sm_120a` Roofline | 8 GiB Fit Verdict |
| :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | :--- |
| **`Unsloth UD-IQ1_S`** *(live smallest GGUF)* | `~1.56+` (shard 1 only) | `9.0823` | **OOM** (`-1,108 MiB` w/o KV) | **OOM** | `10.7291` | — | — | — | **FAIL (OOMs 8 GiB)** |
| **`S0` `siliquant-hf-v1` `4.5 bpw`** | `4.5000` (`256 / 0`) | `19.7168` | `20.3125` (`-12,608`) | `20.5274` (`-12,828`) | `10.7291` | `2,480.0 / 0` | — | `689.1` | **FAIL (OOMs 8 GiB)** |
| **`S0b` `siliquant-hf-v1` `3.0 bpw`** | `3.0000` (`256 / 0`) | `13.7760` | `14.3718` (`-6,525`) | `14.5866` (`-6,745`) | `10.7291` | `1,976.7 / 0` | — | `864.6` | **FAIL (OOMs 8 GiB)** |
| **`Obstruction` `IQ2_XXS` `100%` GPU** | `2.0625` (`256 / 0`) | `8.9697` | `9.5654` (`-1,603`) | `9.7803` (`-1,823`) | `10.9955` | `1,512.5 / 0` | — | `1,129.9` | **FAIL (PROVEN OOM)** |
| **`S1` Std `llama.cpp` `IQ1_S` (stripped)** | `1.5625` (`256 / 0`) | `7.0947` | `7.6904` (`+317.0`) | `7.9053` (`+97.0`) | `10.9955` | `1,452.5 / 0` | `140.6–175.8` (`234.4`) | `1,176.6` | **MARGINAL** (`97 MiB` @ 64K; no KN/lattice) |
| **`S2` Std `llama.cpp` `IQ3_XXS` Hybrid** | `3.0625` (`128 / 128`, 50% hit) | `6.9775` | `7.5732` (`+437.0`) | `7.7881` (`+217.0`) | `16.7377` | `1,448.7 / 183.8` | `36.8–62.3` (`83.0`) | `83.0` | **PASS (SLOW)** (fits 31G RAM, not 16G) |
| **`B1` BANKAI `SiliQwen-4-8GB-Pure`** | **`1.5625` `D4/4D4*` (`256 / 0`)** | **`6.9941`** | **`7.5899` (`+420.0`)** | **`7.8047` (`+200.0`)** | **`10.3234`** | **`1,349.5 / 0.0`** | **`151.4–189.2`** (`252.3`) | **`1,266.4`** | **PASS — 100%-GPU SPEED APEX** |
| **`B2` BANKAI `SiliQwen-4-8GB-Pro`** | **`2.1250` `D4/4D4` (`184 / 72`, 88% Zipf)** | **`6.8623`** | **`7.4580` (`+555.0`)** | **`7.6729` (`+335.0`)** | **`12.5646`** | **`1,386.4 / 30.6`** | **`98.7–184.2`** (`245.6`) | **`498.7`** | **PASS — QUALITY+SPEED APEX (16G+ RAM)** |
| **`B2-Max` BANKAI `4.125 bpw` Hybrid** | **`4.1250` `E8+H64` (`96 / 160`, 65% Zipf)** | **`6.9355`** | **`7.5313` (`+480.0`)** | **`7.7461` (`+260.0`)** | **`19.9914`** | **`1,483.7 / 173.3`** | **`38.2–66.1`** (`88.1`) | **`88.1`** | **PASS — 4-BIT NEAR-LOSSLESS (31G RAM)** |

---

## 4. Opt-In `SiliLoop` (SiliNkling / Inkling-Style Adaptive Recurrence) + `D^3` `M_3` Halting & `Shadow-GDN` Sizing

Because `Qwen4-35B-A3B` (`2.815B–3.323B` active) closely matches `Inkling-2-Mini`'s active parameter scale, we merge our verified **`Moissanite-Labs/sililoop`** (`main @ bfad53c`) + **`Moissanite-Labs/silqing`** (`silqing-v2 @ e2afdae`, our `SiliNkling` flagship) loop-dynamics directly into `SiliQwen-4`, upgraded with our Dec-04 **`D^3` `M_3` / `Depth-Jerk` (`Delta^3 h`) adaptive halting** and **`AdamWJerkBrake + PlantTwoCountCa2Guard`** (`Moissanite-Labs/silitrain @ 205fc19`) for Brev `sm_120a` adapter training:

- **Zero Extra QSA KV Cache (`0 B`):** Directly reuses `sililoop/loop_core.py` (`ZeroKvLoopSpec`), `sililoop/loopcd.py` (`LoopCD-Hidden` + FP32 outlier mask), and `sililoop/riccati.py` (`orthonormalize_double_gs`, `riccati_cayley_damp`, `rho < 0.618034`, subspace leak `<= 1e-7`). Inner passes `k = 1..K-1` read committed QSA KV without writing; only the final pass `k = K` commits the token's `(K, V)` and indexer key.
- **Read-Only `Shadow-GDN` (`0 B` HBM Overhead!):** In Gated DeltaNet decode (`y = (exp(g) S_prev)^T q + (k^T q) * beta * (v - (exp(g) S_prev)^T k)`), computing `y` during inner passes `k = 1..K-1` **never needs to overwrite `S_prev` in HBM**; `S_new` is committed strictly on the final pass `k = K`. Even if an alternative rollout-shadow variant materializes explicit FP32 GDN + BF16 `conv1d` copies for all looped GDN layers, the buffer is only **`12.375 MiB`** (`8L`) or **`18.562 MiB`** (`12L`).
- **`D^3` `M_3` Adaptive Halting & `Depth-Jerk` (`Delta^3 h`) Early Exit:** Extends `sililoop/halting.py` (`evaluate_norm_gated_halt`, checking `sr_clean`, `cos >= 0.75`, `rho < 0.6180`) with Dec-04 third-order depth-jerk curvature (`silitrain/bio_convergence.py:depth_jerk_energy`), halting easy tokens at `K=1` while letting high-jerk / ambiguous reasoning tokens loop to `K=2..3` (and gating `SlicedLoRA` adaptation on Brev `sm_120a` via `AdamWJerkBrake` + `PlantTwoCountCa2Guard` to prevent outlier gradient cliffs on quantized `256E` MoE).
- **Exact Adapter + Shadow VRAM Totals (Strictly `< 60 MB`!):**

| `SiliLoop` Configuration (`r=16`, `gate_r=16`, `2` Pass Slices `K=2,3`, `BF16`) | Effective Depth (`K=2` / `K=3`) | Adapter Params (`%` of 35B Core) | Adapter VRAM (`MB` / `MiB`) | Total VRAM Delta (Read-Only / Explicit Shadow-GDN) | Max Unique Experts / Looped Layer (`K=2` / `K=3`) | Fits `B1` & `B2` @ `64K` Inside `8 GiB`? |
| :--- | :---: | ---: | ---: | ---: | :---: | :---: |
| **`8L` Core** (`2` cycles `L16..L23`: `6` GDN + `2` QSA) | `48L` / `56L` | `10,461,184` (`0.0299%`) | `20.92 MB` (`19.95 MiB`) | **`20.92 MB`** / **`33.90 MB`** (`< 60 MB` PASS) | `16` / `24` (`+64` calls @ `K=2`) | **YES** (`B1` `+180 MiB` free; `B2` `+303 MiB` free) |
| **`12L` Core** (`3` cycles `L12..L23`: `9` GDN + `3` QSA) | `52L` / `64L` | `15,687,680` (`0.0448%`) | `31.38 MB` (`29.92 MiB`) | **`31.38 MB`** / **`50.84 MB`** (`< 60 MB` PASS) | `16` / `24` (`+96` calls @ `K=2`) | **YES** (`B1` `+170 MiB` free; `B2` `+287 MiB` free) |

- **Empirical Gating Policy:** Adding `SiliLoop` to the Brev build is **strictly gated** on sibling worker `qwen4-loop-probe`'s blind `L0..L5` iso-parameter test (`2.0 bpw` `K=1` + `SlicedLoRA` vs `2.0 bpw` `K=2` `SiliLoop`). If `qwen4-loop-probe` returns `GO`, we run `~15 min` (`~$1.20`) of `AdamWJerkBrake + PlantTwoCountCa2Guard` LoRA loop-recovery training on Brev `sm_120a`; if `KILL`, `SiliQwen-4` ships cleanly at `K=1` with `0` loop overhead.

---

## 5. Existing Codebase Reuse Audit (`SiliNkling`/`SiliLoop` + `SiliQwen` + `SiliQuant` + `SiliKernels` + `SiliTrain`)

All seven Moissanite-Labs repositories audited below are verified **public (`isPrivate = false`, `Apache-2.0`)** and locally checked out under `$HOME/Projects/`:

| Local Repo & Active Branch / `HEAD` | Directly Reusable Components for `SiliQwen-4` | Exact Engineering Deltas Needed for `Qwen4-35B-A3B` |
| :--- | :--- | :--- |
| **`Moissanite-Labs/sililoop`** (`main @ bfad53c`, `isPrivate=false`) | **Header-only C++20/C11 + Python core:** `Hyst2ClassLruCache` (`ClassLRU CRF=128`, `cpu_share` chatter filter, `Monna 2^7=128`), `WRouterLookahead`, `verify_kirchhoff_invariants` (`0` VRAM-overlap bugs!), `ZeroKvLoopSpec`, `LoopCD-Hidden`, `orthonormalize_double_gs`, `riccati_cayley_damp`, `evaluate_norm_gated_halt`, `sililoop_core.hpp`, `sililoop_c_abi.h`. | Extend `Monna 2^7=128` -> **`Monna 2^8=256`** for `256E` Qwen4 experts to directly drive Option `B2` (`184/256` VRAM + `72/256` Pinned RAM) & `B2-Max` (`96/256` VRAM) dynamic hot/cold residency + next-layer router lookahead; add `D^3` `M_3` depth-jerk criterion to `evaluate_norm_gated_halt` & Read-Only `Shadow-GDN` hook. |
| **`Moissanite-Labs/silqing`** (`silqing-v2 @ e2afdae`, `isPrivate=false`, *SiliNkling flagship*) | Proven bare-metal `sm_86` MoE engine (`silqing_engine.hpp`, `silqing_kernels_sm86.cu`, `silqing_arena.hpp`), `IMMA K=64`, Split-K BF16 MMA, `ClassLRU CRF(128)`, `LoopCD-Hidden`, and `verify_silqing.py` pre-load verifier. | Scale MoE dispatch tables from `Inkling-2-Mini` to `Qwen4`'s `256E` `top-8` + `1` sigmoid-gated shared expert + `4`-stream `GatedResidual` mixing (`hc_count=4`, `hc_lowrank=256`) + deterministic token-centric gather (`DetReduce`). |
| **`Moissanite-Labs/siliqwen`** (`siliqwen-v2 @ f12b2e1`, `isPrivate=false`) | `siliqwen/mxfp8.py` (`E4M3FN+UE8M0` `8.25 bpw`), `siliqwen/verify_v2.py` (`O_NOFOLLOW`, IEEE `CRC-32`, pre-load bundle verifier), `siliqwen/_validation.py`, `kernels/siliqwen2_arena.hpp` (static arena + `100 Hz` NVML sampler + `Murmur3-fmix32` `IRIS` + `Hamming(72,64)` SECDED), `siliqwen/sililoop.py`. | Upgrade `.slqw v2` (hardcoded `Qwen2.5-1.5B` dense 28L) -> **`.slqw v4`** container supporting `40L` hybrid (`30L` GDN + `10L` QSA), `4`-stream `GatedResidual`, `256E` routed MoE (`top_k=8`), Zipf hot/cold expert partition table, CPU-pinned `embed_tokens` + `PLE` sidecar offsets, and `D4/4D4*` / `D4/4D4` / `E8+H64` descriptors. |
| **`Moissanite-Labs/siliquant`** (`feat/beehive-e8-bw16-posttrain-kn @ 586d988`, `isPrivate=false`) | `studies/beehive-e8-bw16-posttrain-kn/beehive_lattice_kn.py`: exact `decode_dn()`, `decode_e8()`, `fwht_orth()` (`H64`/`H128`), `voronoi_e8_quantize_blocks()`, `kempf_ness_diag_balance()`, `kempf_ness_gl_balance()`, exact `RM(1,4) -> E8 -> BW16` index-2 verifier. | Add vectorized GPU (PyTorch/Triton) batch wrappers of `kempf_ness_diag_balance()` over all `5,518,080` `G_diag` DOFs, offline `GL(128)^16` `H128` PLE folder, and `D4/4D4*` (`6`-bit) + `D4/4D4` (`8`-bit) modulo-quotient bit-packers (`0.0` round-trip error verified). |
| **`Moissanite-Labs/silikernels`** (`feat/detreduce-core-fix-a @ 9ce31a2`, `isPrivate=false`) | `detreduce_core/detreduce_core.py`: `Fix A` (`2`-pass per-seq `pow2` `amax` + adaptive `Q_safe` `int64` tree, **`CPU-oracle PASS; sm_120a silicon validation pending`**), `Fix B2` (`1`-pass unit-scale Split-K GEMM), `0`-spill `sm_86` PTX patterns & `AVX-512` `Had.16.3` kernels. | Author `sm_86` (local RTX 3080 8GB) & `sm_120a` (Brev Blackwell `kind::mxf4nvf4`) zero-spill kernels for: (1) online `H64` FWHT + `D4/4D4*` (`1.5625 bpw`) & `D4/4D4` (`2.125 bpw`) fused dequant-GEMV; (2) deterministic token-centric `256E` `top-8` MoE gather (fixing `index_add_` nondeterminism); (3) `FP32` GDN recurrent step + `conv1d`; (4) QSA block-4 sparse indexer + `NVFP4` KV FlashDecode (`Fix A`). |
| **`Moissanite-Labs/silitrain`** (`feat/grand-convergence-bio-jerk-s5 @ 205fc19`, `isPrivate=false`) | `silitrain/bio_convergence.py`: `AdamWJerkBrake`, `PlantTwoCountCa2Guard`, `depth_jerk_energy` (`Delta^3 h`), `MycoDualCurrencyMoE`, `CoupledBioEnsemble`, plus zero-backprop ES/valve calibration (`es_core.py`, `valves.py`). | Wire `AdamWJerkBrake + PlantTwoCountCa2Guard` into Brev `sm_120a` calibration & optional `SiliLoop` `SlicedLoRA` recovery; run `MycoDualCurrencyMoE` telemetry over Qwen4's `40L x 256E` router histograms to monitor Zipf-tail balance (`H_bal`). |
| **`Moissanite-Labs/siligemma`** (`siligemma-v2-r3 @ 25312e9`, `isPrivate=false`) & `aletheia-hf-publish` | `kernels/siligemma_arena.hpp` & `siligemma_kernels_sm86.cu`: **proven async host-pinned PLE DMA staging (`off_p6_ple_stage`, `+1.17%` stall on RTX 3080 8GB!)**, `0 B` dynamic alloc `128K` static arena; `$HOME/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh` (`SOP-13`). | Adapt async pinned-RAM PLE gather to Qwen4's **Layer-2 SplitMix64 hashed 16-head n-gram lookup** (`16` rows × `128` dim = `1,056 B` at `4.125 bpw` -> `4 KiB` H2D) and pair with `sililoop` `WRouterLookahead` async cold-expert DMA (`B2`); stage final verified `.slqw4` strictly under `$HOME/hf-releases/SiliQwen-4-8GB/` (`WEIGHTS=0` in `expedition/`). |

---

## 6. Turnkey Costed Cloud Build (`Brev sm_120a 95 GiB`) & Local `RTX 3080 8GB` Verification Plan

### 6.1 Brev Hardware Selection & Hard Cost Estimate (`< $8.00` Target, `$10.00` Hard Cap)
- **Proven Instance SKU:** `aws g7e.2xlarge` (`1x NVIDIA RTX PRO 6000 Blackwell Server Edition`, `96 GB` / **`94.97 GiB` usable VRAM**, `8 vCPU`, `64 GiB` RAM, **`$4.0357/hr`**) OR `g7e.4xlarge` (`16 vCPU`, `128 GiB` RAM, **`$4.80/hr`**, already live-proven in `EXP-BREV-POLYMERIZED-SM120` with `BREV_INSTANCES=0`). **Recommend `g7e.4xlarge` (`$4.80/hr`, `128 GiB` host RAM)** so the full `38.15 GiB` BF16 PLE table + `65.26 GiB` BF16 text-core (`+29.71 GiB` free VRAM!) stay comfortably in RAM/VRAM with zero swap thrashing!
- **Exact Step-by-Step Time & USD Breakdown (Single Uninterrupted Session on `g7e.4xlarge` @ `$4.80/hr`):**

| Stage | Operation on Brev `g7e.4xlarge` (`95 GiB` `sm_120a`, `128 GiB` RAM) | Est. Wall Time | Est. USD |
| :--- | :--- | ---: | ---: |
| **0. Pre-flight (Local CPU)** | Unit-test quantizer, `D4/4D4*` + `D4/4D4` + `E8+H64` roundtrip (`0.0` err), `G_diag` KN invariance (`< 1e-13`), and `.slqw v4` packer on synthetic mini-Qwen4 (`$0.00` local, `0` cloud dollars wasted on bugs!). | `0 min` cloud | **`$0.00`** |
| **1. Provision + Fast HF Pull** | `brev create siliqwen4-build --type g7e.4xlarge` + `hf_transfer` pull of `Qwen/Qwen4-35B-A3B` (`105.84 GiB` @ `~400–800 MB/s` AWS NVMe). | `8–12 min` | `$0.64–$0.96` |
| **2. Teacher Baseline + Zipf Profiling** | Load BF16 text-core on GPU (`65.26 GiB`) + PLE on `128 GiB` RAM (`+29.71 GiB` VRAM free). Run held-out **BF16 teacher baseline** (WikiText-2, C4/code/math, tool-call, multilingual EN/ZH/JA/DE) & record exact `40 x 256` **Zipf expert-selection histogram** + activation Gram statistics on calibration split. | `10–15 min` | `$0.80–$1.20` |
| **3. `T2` Gauge-Respecting `PostTrain-KN` + Offline `GL(128)^16` PLE** | Apply exact closed-form `5,518,080` `G_diag` equilibration across `40 x 256` routed SwiGLU + shared + GDN + QSA (`max |Delta f_0| <= 1e-5` BF16 verified!) and fold `GL(128)^16` `KN * H128` offline into the `38.15 GiB` Layer-2 PLE table + `ple.{key,value}_proj`. | `5–8 min` | `$0.40–$0.64` |
| **4. Quantize & Pack `B1`, `B2`, `B2-Max` (`.slqw v4`) + `CRC-32`/`IRIS`** | GPU-accelerated quantization & bit-exact pack/unpack verification (`0.0` lattice round-trip error) for `B1` (`1.5625 bpw`), `B2` (`2.1250 bpw`, Zipf-sorted `184` hot / `72` cold), `B2-Max` (`4.1250 bpw`), and `9.84 GiB` offline-`H128` `4.125 bpw` CPU-PLE. | `12–18 min` | `$0.96–$1.44` |
| **5. Held-Out Evaluation + `llama.cpp` Control** | Score `B1`, `B2`, `B2-Max` vs BF16 teacher on identical disjoint splits (PPL, top-k KL, Needle `32K/64K`, tool-call `<tool_call>` JSON/XML wire, coding, multilingual language-purity). Run 10-min `llama.cpp` `IQ1_S`/`IQ3_XXS` control for comparison table. | `15–22 min` | `$1.20–$1.76` |
| **6. Artifact Push / Pull + Hard Teardown** | Push verified `.slqw4` staging artifacts directly from Brev to private staging repo (or pull to `$HOME/hf-releases/SiliQwen-4-8GB/`), flush receipts + `SHA256SUMS`, execute **`brev delete siliqwen4-build --yes`**, confirm **`BREV_INSTANCES=0`**. | `10–15 min` | `$0.80–$1.20` |
| **TOTAL (Without `SiliLoop` / With Optional `SiliLoop` if `GO`)** | **`60–90 min` (`75–105 min` w/ optional `15 min` SiliLoop LoRA)** | **`60–90 min`** | **`$4.80–$7.20`** *(cap `$10.00`, `<= 11.1%` of `$89.72` Brev pool)* |

### 6.2 Turnkey Brev Provisioning & Fail-Safe Teardown Skeleton (Zero Spend Until Approved)
```bash
# Step 0: Local pre-flight CPU self-test FIRST (0 cloud dollars burned on typos!)
CUDA_VISIBLE_DEVICES="" PYTHONDONTWRITEBYTECODE=1 python3 -I -B tests/test_siliqwen4_pack_cpu.py

# Step 1: Provision single Brev RTX PRO 6000 Blackwell (95 GiB VRAM, 128 GiB RAM, $4.80/hr)
brev create siliqwen4-build --type g7e.4xlarge --disk 300
trap 'brev delete siliqwen4-build --yes || true; brev ls --all' EXIT

# Step 2: Sync build scripts ONLY (0 secrets, 0 chabi/*) and run pipeline with hard 95-min timeout
brev copy ./siliqwen4_build/ siliqwen4-build:/workspace/siliqwen4_build/
brev exec siliqwen4-build "timeout 5700 bash /workspace/siliqwen4_build/run_build_and_eval.sh"

# Step 3: Pull receipts + verified .slqw4 artifacts strictly to $HOME/hf-releases/ (WEIGHTS=0 in expedition!)
mkdir -p "$HOME/hf-releases/SiliQwen-4-8GB"
brev copy siliqwen4-build:/workspace/out_receipts/ ./receipts/
brev copy siliqwen4-build:/workspace/out_bundle/ "$HOME/hf-releases/SiliQwen-4-8GB/"

# Step 4: Mandatory teardown & zero-instance proof
brev delete siliqwen4-build --yes
brev ls --all --json | tee ./receipts/brev_ls_post_delete_zero.txt
```

### 6.3 Hard Calibration, Quality, Local `RTX 3080 8GB` NVML & `SOP-13` Kill Gates

Every shipped artifact MUST pass **all 7 gates fail-closed** before public release under `ahrazzle/...`:

1. **Gate 1 — Exact Mathematical & Container Integrity:** `0.0` lattice pack/unpack round-trip error across all `1,466` text-core + PLE tensors; `max |Delta f_0| <= 1e-5` (BF16) post-`PostTrain-KN` (`5.52M G_diag`) and offline `GL(128)^16` PLE fold; IEEE `CRC-32` + `Murmur3-fmix32` `IRIS` + `O_NOFOLLOW` pre-load verification PASS.
2. **Gate 2 — Held-Out Perplexity & KL Divergence vs. BF16 Teacher (Disjoint Splits):**
   - `B1` (`1.5625 bpw` Pure-VRAM) promotes iff held-out WikiText-2 `Delta_NLL <= +0.08` (`~+8.3%` PPL) and mean top-64 `KL(BF16 || Quant) <= 0.12`.
   - `B2` (`2.1250 bpw` Zipf-Pro) promotes iff held-out WikiText-2 `Delta_NLL <= +0.04` (`~+4.1%` PPL) and mean top-64 `KL <= 0.06`.
   - `B2-Max` (`4.1250 bpw` 31G Hybrid) must hit `Delta_NLL <= +0.015` and `KL <= 0.02`.
3. **Gate 3 — Long-Context `32K` / `64K` Needle-in-a-Haystack (`NVFP4` KV + `FP32` GDN):** `>= 95%` exact needle retrieval at `32K` and `64K` context using Qwen4's native `NVFP4` KV cache + `FP8` QSA indexer + `FP32` GDN state (proving zero GDN decay corruption or indexer drift).
4. **Gate 4 — Tool-Call, Coding & Multilingual Purity (`#45`/`#70` Guard):** `100%` valid `<tool_call><function=...><parameter=...>` wire formatting on 20-case JSON/code suite; `>= 90%` of BF16 teacher pass-rate on held-out Python/math sanity set; `<= +2.0 pp` language-mixing regression vs. BF16 teacher across EN/ZH/JA/DE prompts.
5. **Gate 5 — Live Local `RTX 3080 Laptop 8GB` (`sm_86`) + `31 GiB` RAM Hardware Verification:**
   - Wrapped strictly via `host_resource_guard.py --exec --min-mem-gib 12 --require-gpu-idle`.
   - Peak `cudaMemGetInfo` VRAM **`<= 7,900 MiB` (`<= 7.71 GiB` at `32K` / `<= 8,000 MiB` at `64K`)**, **`0 B`** dynamic allocation over `1,000` decode steps, `0` `compute-sanitizer --tool memcheck` errors, `0` SASS `LDL`/`STL` register spills (`<= 48` regs where applicable).
   - Live `100 Hz` NVML power/energy telemetry (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_tok_per_j`, `energy_wh_run`, `gpu_temp_c`, `throttle_mask`, `unknown_bits`) logged in JSON receipt tagged `"energy_power_status": "UNCONTROLLED_LAPTOP_NOT_CLAIMED"` with mandatory verbatim disclaimer: *"Energy readings are not guaranteed to be consistent due to uncontrollable variables (thermal state, ambient temperature, fan curve, and dynamic power limits)."*
6. **Gate 6 — Determinism (`DetReduce-Core Fix A/B2`):** `3x` repeated greedy decode produces byte-identical full-vocabulary logits (`0`-ULP across batch/split perturbations on CPU-oracle & live `sm_86`/`sm_120a` kernels).
7. **Gate 7 — `SOP-13` Public Hugging Face Publishing (`ahrazzle/SiliQwen-4-8GB`):**
   - Staged strictly under **`$HOME/hf-releases/SiliQwen-4-8GB/`** (`WEIGHTS=0` inside `$HOME/Projects/expedition/`!).
   - Valid root `config.json` (`trackDownloads: true`), inherited `license: apache-2.0` + `NOTICE_UPSTREAM_LICENSE.txt` (`Qwen/Qwen4-35B-A3B`), complete `SHA256SUMS`, `0` internal expedition/swarm jargon, published via `$HOME/.agents/skills/aletheia-hf-publish/scripts/publish_hf_artifact.sh` to collection `ahrazzle/siliquant-flagships-6b09fd348ec8b911eb469008`.
