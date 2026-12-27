# HorizonKV (HKV)

![HorizonKV](assets/horizonkv_banner.jpg)

**Constant-VRAM (`O(1)`) and Constant-Host-RAM (`O(1)`) attention for frozen Transformers, Sparse MoEs, Hybrid QSA models, and Multi-Head Latent Attention (MLA) via Dual-Channel Exact Box-Bound NVMe Direct-I/O (`L4`) virtual attention, fused Metal `int8` FlashDecoding, and persistent cold sessions.**

HorizonKV (`v0.2.0`, MIT) bolts directly onto frozen pretrained models with **zero weight retraining** and **zero mandatory calibration**. It replaces linearly growing GPU KV caches with a flat **`10–56 MiB`** GPU working set, spills cold blocks straight to NVMe with OS page-cache bypass (`F_NOCACHE` on macOS, `posix_fadvise(POSIX_FADV_DONTNEED)` on Linux -> **`0.000 MiB` permanent host RAM**), indexes cold blocks via a compact Dual-Channel Exact Min-Max + Midpoint Box Bound (`DC-Box`), and persists sessions to NVMe for millisecond cold resume without re-prefilling.

Supported backends and adapters:
- **Apple Silicon MLX** (`horizonkv.attach`, `hkv` CLI): Dense GQA (`Llama`, `Qwen2`, `Qwen3`, `Mistral`, `Gemma`), pure full-attention Sparse MoE (`Qwen3-MoE`), hybrid linear + `QSAIndexer` MoE (`Qwen4-35B-A3B`), and Multi-Head Latent Attention (`DeepSeek-V2`, `DeepSeek-V3`, `Kimi-K2`).
- **PyTorch / CUDA MLA** ([`horizonkv/torch_mla.py`](horizonkv/torch_mla.py), [`scripts/bench_cuda_mla.py`](scripts/bench_cuda_mla.py)): Absorbed-space `(c_KV, k_pe)` persistent NVMe `L4` session cache for DeepSeek-V2/V3/V4 servers (9/9 unit tests passing, 610K cold resume parity-verified on CPU, CUDA-ready via `--device cuda`).
- **Native Zig / Metal** (`hkv tf`): CLI launcher auto-injecting `--horizon-kv <dir>` for TensorFold native Direct-I/O `L4` binaries.

---

## 1-Command Install & Universal Bolt-On

No forced PyTorch dependency on Apple Silicon (PyTorch is optional for the CUDA MLA backend).

```bash
# Install directly from GitHub
pip install git+https://github.com/ashhart/HKV.git

# Or editable local install with test suite
pip install -e ".[dev]"

# Optional PyTorch / CUDA MLA backend
pip install -e ".[cuda]"
```

### Drop-In Python API (1 Line, Auto-Detects GQA / MoE / Qwen4 / MLA)

```python
import horizonkv
from mlx_lm import load, generate

model, tokenizer = load("mlx-community/DeepSeek-Coder-V2-Lite-Instruct-4bit-mlx")
horizonkv.attach(model, nvme_dir="/tmp/hkv_l4")  # zero weight copies, zero calibration

cache = model.make_cache()
text = generate(model, tokenizer, prompt="...", prompt_cache=cache, max_tokens=256)
print(horizonkv.cache_stats(cache))

# Persist NVMe session for millisecond cold resume later (zero re-prefill!)
horizonkv.save_session(cache, "/tmp/my_agent_session")
horizonkv.close_cache(cache)

# Resume cold session in ~10-20 ms with 0 MiB host RAM
reloaded = horizonkv.load_session("/tmp/my_agent_session")
```

### Universal `hkv` CLI (Zero-Code Bolt-On for Any MLX App or Server)

```bash
hkv info                                                     # verify adapters & Metal device
hkv run mlx-community/Qwen4-35B-A3B-4bit-text -p "..."       # run any model with live KV telemetry
hkv chat mlx-community/Qwen3-30B-A3B-Instruct-2507-4bit      # interactive chat with /stats
hkv serve mlx-community/Qwen4-35B-A3B-4bit-text --port 8080  # OpenAI-compatible mlx_lm.server + HKV
hkv wrap -- python your_existing_mlx_app.py                  # bolt HKV onto any unmodified MLX script
hkv tf --bin mlx_tf -- --model ...                           # launch TensorFold with --horizon-kv
```

---

## Receipted Hardware Results

Every number below resolves to a saved JSON receipt in [`reports/`](reports/). GPU memory (`mx.get_peak_memory()`, `mx.get_active_memory()`), OS Process RSS (prefill and post-probe split explicitly), GPU KV, permanent `L4` Host RAM, and `L4` NVMe disk usage are all reported directly.

### 1. Frontier `Qwen4-35B-A3B` (256 Experts, 1M Native): Live `1,048,576`-Token Head-to-Head

Even with 30 linear-attention layers and Alibaba's `QSAIndexer`, stock `Qwen4-35B-A3B` pins **`25.00 GiB` of GPU KV VRAM** across its 10 `full_attention` layers per 1M-token session (`100 GiB` at `B=4`). HorizonKV aligns `F_NOCACHE` NVMe `int8` KV + exact `fp16` indexer blocks to Qwen4's 4-token block layout ([`palimpsest/mlx_x0/qwen4_hkv.py`](palimpsest/mlx_x0/qwen4_hkv.py)).

#### Head-to-Head Stock Apple MLX vs HorizonKV at `1,048,576` Tokens (Exact Same Document & 8 Needles)

Receipts: [`reports/phase8_qwen4_35b_stock_1m_receipt.json`](reports/phase8_qwen4_35b_stock_1m_receipt.json) vs [`reports/phase8_qwen4_35b_1m_receipt.json`](reports/phase8_qwen4_35b_1m_receipt.json).

| Metric (`Qwen4-35B-A3B-4bit-text`, `1,048,576` tokens) | Stock Apple MLX | **HorizonKV NVMe `L4`** | Delta |
|---|---:|---:|---:|
| **Live 1M 8-Needle Recall (`5%–95%` depths)** | `8/8 (100.0%)` | **`8/8 (100.0%)`** | **Exact 100% parity** |
| **Full-Attention GPU KV VRAM** | `25.00 GiB` | **`10.00 MiB`** | **`2,560.0×` smaller** |
| **Peak GPU Memory (Weights + State)** | `57.60 GiB` | **`30.97 GiB` (`0.000 GiB` growth)** | **`-26.63 GiB` saved** |
| **OS Process RSS (Prefill / Post-Probes)** | `2.86 / 2.87 GiB` | `29.86 / 34.32 GiB` *(see note)* | Flat `29.86 GiB` across 1M |
| **Permanent `L4` Host RAM** | — | **`0.0000 GiB`** | **`0 B` Host RAM** |
| **`L4` NVMe Direct-I/O Disk** | `0 GiB` | `10.70 GiB` | `F_NOCACHE` bypass |
| **Avg 1M Prefill Speed** | `554.3 tok/s` (`31m 45s`) | **`639.4 tok/s`** (`27m 32s`) | **`+15.4%` faster** |
| **Decode Speed @ 1,048,576 Tokens** | `36.4 tok/s` | **`62.0 tok/s`** | **`1.70×` faster** |
| **Cold 1M Session Resume (`save` / `open` / TTFT)** | `31m 45s` re-prefill | **`85.9 ms` / `17.0 ms` / `556.1 ms`** (`hit=True`, `0.000 MiB` host) | **`3,425×` faster cold TTFT** |

*RSS note: During the `131K -> 1,048,576` prefill sweep, HorizonKV OS Process RSS stays flat at **`29.85 -> 29.86 GiB`** (`+0.01 GiB`); the top-level `process_rss_post_probes_gib` (`34.32 GiB`) reflects transient Metal/Python buffers allocated while snapshotting and running all 8 recall probes sequentially in the same process.*

#### Strict Autoregressive Long-Context KL Divergence & Perplexity (`Qwen4-35B-A3B`)

Receipt: [`reports/phase9_groundbreaking_receipt.json`](reports/phase9_groundbreaking_receipt.json) (`eval_n=256` strict `chunk=1` autoregressive tokens on held-out WikiText-2, Stock Apple MLX vs HorizonKV NVMe `L4` at `10.07 MiB` GPU KV and `0.000 MiB` Host RAM).

| Context | Stock PPL | **HorizonKV PPL** | `ΔPPL` | **KL (`nats`)** | **Top-1 Agreement** | GPU KV | `L4` Host RAM |
|---:|---:|---:|---:|---:|---:|---:|---:|
| `32,768` | `5.696` | **`5.522`** | `-3.05%` | **`0.0359`** | **`92.97%`** | `10.07 MiB` | `0.000 MiB` |
| `65,536` | `5.357` | **`5.350`** | **`-0.13%`** | **`0.0465`** | **`91.02%`** | `10.07 MiB` | `0.000 MiB` |

#### Multi-Session `Qwen4-35B-A3B` Isolated Memory & Speed (`64K → 4×256K`, [`reports/phase8_qwen4_35b_mem_receipt.json`](reports/phase8_qwen4_35b_mem_receipt.json))

| Mode (`Qwen4-35B-A3B-4bit-text`) | Context / Sessions | Peak GPU RAM | Full-Attn GPU KV (`Ratio`) | `L4` Host RAM | `L4` NVMe | Prefill (`tok/s`) | Decode (`tok/s`) |
|---|---|---:|---:|---:|---:|---:|---:|
| Stock `Qwen4-35B-A3B` | `256K, B=1` | `38,695.5 MiB` | `6,400.0 MiB` (`1×`) | `0.000 MiB` | `0.0 MiB` | `1,451.2` | `55.6` |
| **HorizonKV NVMe `L4`** | `256K, B=1` | **`31,714.8 MiB`** | **`10.00 MiB` (`640×`)** | **`0.000 MiB`** | `2,662.5 MiB` | **`1,822.8` (`1.26×`)** | **`56.3`** |
| Stock `Qwen4-35B-A3B` | `256K, B=4` (`1M` tot) | `58,627.8 MiB` (`57.25 GiB`) | `25,600.0 MiB` (`1×`) | `0.000 MiB` | `0.0 MiB` | `1,193.9` | `59.0` |
| **HorizonKV NVMe `L4`** | **`256K, B=4` (`1M` tot)** | **`33,417.5 MiB` (`32.63 GiB`, `-24.6 GiB`)** | **`40.00 MiB` (`640×`)** | **`0.000 MiB`** | `10,650.0 MiB` | **`1,733.2` (`1.45×`)** | **`57.1`** |

---

### 2. DeepSeek Multi-Head Latent Attention (MLA): MLX Hardware Receipt + PyTorch/CUDA Backend

Stock `mlx-lm` expands DeepSeek-V2's `kv_b_proj` into 16 full heads (`33.75 GiB` GPU KV at `128K` on a 16B model). HorizonKV stores only compressed `(c_KV: 512, k_pe: 64)` in `O(1)` GPU VRAM (`15.71 MiB`) + `F_NOCACHE` NVMe Direct-I/O `B=16` Dual-Channel Box-Bound blocks (`0.000 MiB` Host RAM), scoring cold latents in absorbed query space (`q_nope @ W_UK @ c_KV^T + q_pe @ k_pe^T`, `cos = 0.9999998` vs explicit expansion, supporting 4-bit quantized `kv_b_proj`) with zero calibration or retraining.

#### Live `DeepSeek-Coder-V2-Lite-Instruct` (16B / 64 Experts / 27L MLA, [`reports/phase9_deepseek_mla_receipt.json`](reports/phase9_deepseek_mla_receipt.json))

| Mode (`DeepSeek-Coder-V2-Lite-4bit`) | Context / Sessions | Peak GPU RAM | GPU KV VRAM (`Ratio`) | `L4` Host RAM | `L4` NVMe | Prefill (`tok/s`) | Decode (`tok/s`) |
|---|---|---:|---:|---:|---:|---:|---:|
| Stock MLX MLA | `32K, B=1` | `19,289.2 MiB` | `8,640.00 MiB` (`1×`) | `0.000 MiB` | `0.0 MiB` | `867.4` | `45.7` |
| **HorizonKV MLA NVMe** | `32K, B=1` | **`8,696.7 MiB`** | **`15.71 MiB` (`550×`)** | **`0.000 MiB`** | `544.8 MiB` | **`3,727.4` (`4.30×`)** | `28.2` |
| Stock MLX MLA | `64K, B=1` | `30,411.4 MiB` | `17,280.00 MiB` (`1×`) | `0.000 MiB` | `0.0 MiB` | `755.3` | `25.9` |
| **HorizonKV MLA NVMe** | `64K, B=1` | **`8,696.8 MiB`** | **`15.71 MiB` (`1,100×`)** | **`0.000 MiB`** | `1,098.5 MiB` | **`3,707.0` (`4.91×`)** | **`28.3` (`1.09×`)** |
| Stock MLX MLA | `128K, B=1` | `51,947.9 MiB` (`50.73 GiB`) | `34,560.00 MiB` (`1×`) | `0.000 MiB` | `0.0 MiB` | `367.3` | `14.3` |
| **HorizonKV MLA NVMe** | **`128K, B=1`** | **`8,697.1 MiB` (`8.49 GiB`, `-42.2 GiB`)** | **`15.71 MiB` (`2,200×`)** | **`0.000 MiB`** | `2,205.9 MiB` | **`3,383.4` (`9.21×`)** | **`26.0` (`1.82×`)** |
| **HorizonKV MLA NVMe** | **`128K, B=4` (`524K` tot)** | **`8,744.4 MiB` (`8.54 GiB`)** | **`62.86 MiB` (`2,200×`)** | **`0.000 MiB`** | `8,823.7 MiB` | **`3,293.9`** | **`26.7`** |

- **Live Layerwise Flash MLA NVMe Recall (exact Stock parity, `15.71 MiB` GPU KV, `0.000 MiB` Host RAM):**
  - **`16K`:** HorizonKV **`7/8 (87.5%)`** vs Stock `6/8 (75.0%)` | Cold 16K NVMe resume: `11.2 ms` open, `hit=True`.
  - **`64K`:** HorizonKV **`3/8 (37.5%)`** vs Stock **`3/8 (37.5%)`** (exact model parity; 2.4B-active base model drops off at 64K) | Cold 64K NVMe resume: **`8.9 ms` open / `381.5 ms` TTFT**, `0.000 MiB` Host RAM, `hit=True`.

#### PyTorch / CUDA DeepSeek-V2/V3/V4 MLA Backend ([`horizonkv/torch_mla.py`](horizonkv/torch_mla.py), [`scripts/bench_cuda_mla.py`](scripts/bench_cuda_mla.py))

Built specifically for multi-GPU CUDA serving of DeepSeek MLA models where re-reading 600K–1M old conversations dominates TTFT and Host RAM:
- Uses `posix_fadvise(POSIX_FADV_DONTNEED)` on Linux (`F_NOCACHE` on macOS), persistent `save_session()` / `load_session()`, Dual-Channel `DC-Box` `B=16` pruning, `int8` packed H2D transfer, and `wrap_hf_deepseek_mla(model)` for Hugging Face Transformers.
- **Verified (CPU parity & `9/9` pytest passing; CUDA-ready, not yet wall-clock benchmarked on an NVIDIA GPU):** Single-layer **610,000-token** cold session smoke test (`python scripts/bench_cuda_mla.py --tokens 610000 --layers 1 --device cpu`) reduces active KV from `670.17 MiB` to **`0.582 MiB` (`1,151×`)**, **`0.000 MiB` Host RAM**, **`1.63 ms` cold session open**, **`132.2 KiB/layer` transferred (`5,192×` less PCIe I/O than full reload)**, **`99.83%` NVMe blocks pruned**, and **`8/8 (100.0%)` planted needles + cross-block `[-1..+4]` spans (`cos = 0.99997`)**. To benchmark on CUDA GPUs: `python scripts/bench_cuda_mla.py --device cuda --tokens 610000 --layers 60`.

---

### 3. Real-Tensor Offload Paradigm Head-to-Head (`FlexGen` vs `ShadowKV` vs `HorizonKV DC-Box`)

Evaluated on **real extracted 65,536-token `Meta-Llama-3.1-8B-Instruct` Layer-15 K/V tensors** and 64 real passkey-query vectors (16 questions × 4 GQA heads) from held-out WikiText-2 ([`reports/phase9_groundbreaking_receipt.json`](reports/phase9_groundbreaking_receipt.json)).

- **Zero-Underestimation Theorem (Empirical Proof):** Across all **`262,144`** real `(query, B=16 block)` pairs, the exact min-max upper bound $\text{UB}(q, b) = s_b (\max(q, 0) \cdot b_{\max} + \min(q, 0) \cdot b_{\min})$ recorded **`0 / 262,144` violations (`0.000000%`)** on real post-RoPE keys.
- **Dual-Channel `DC-Box` (`UB ∪ Midpoint`, zero extra NVMe bytes):** Combining exact upper-bound selection (catches sharp isolated 1-token needles) with box midpoint centroid scoring (eliminates high-variance noise-block bias on multi-token semantic spans) cuts query I/O **`29.2×`** vs FlexGen and **`3.7×`** vs ShadowKV while keeping **`0.0 MiB` Host RAM**.

| Offload Method (`64K`, Real `Llama-3.1-8B` Layer-15 K/V) | GPU KV | **Permanent Host RAM** | **Bytes Read / Query** | I/O Reduction | Top-32 Exact Recall | Softmax Mass | Attn Output Cosine | Calibration |
|---|---:|---:|---:|---:|---:|---:|---:|---|
| **FlexGen** (Full KV Offload) | `0.0 MiB` | `8,192.0 MiB` | `8,192.0 MiB` | `1.0×` | `100.0%` | `100.0%` | `1.0000` | None |
| **ShadowKV** (Post-RoPE SVD-32) | `56.6 MiB` | `3,072.0 MiB` | `1,024.0 MiB` | `8.0×` | `28.56%` | `23.78%` | `0.8000` | SVD fit |
| **ShadowKV** (Pre-RoPE SVD-32) | `56.6 MiB` | `3,072.0 MiB` | `1,024.0 MiB` | `8.0×` | `94.09%` | `36.06%` | `0.8939` | Pre-RoPE SVD |
| **HorizonKV `DC-Box` NVMe `L4`** | **`56.6 MiB`** | **`0.000 MiB`** | **`280.5 MiB`** | **`29.2×` (`3.7×` vs ShadowKV)** | **`86.04%`** (`92.9%` pruned) | **`35.20%`** | **`0.8637`** | **None (post-RoPE & MLA)** |

---

### 4. Pure `48/48` Full-Attention Sparse MoE: `Qwen3-30B-A3B-Instruct-2507` (128 Experts, 256K Native)

Compiled in **12.6 seconds** of tomography with zero weight updates. Receipts: [`reports/phase8_qwen3_30b_moe_receipt.json`](reports/phase8_qwen3_30b_moe_receipt.json) and [`reports/phase9_groundbreaking_receipt.json`](reports/phase9_groundbreaking_receipt.json).

| Mode (`Qwen3-30B-A3B-2507-4bit`, `48L/4KV`) | Context / Sessions | Peak GPU RAM | GPU KV State (`Ratio`) | Prefill (`tok/s`) | Decode (`tok/s`) |
|---|---|---:|---:|---:|---:|
| Teacher full-KV | `64K, B=1` | `23,653.2 MiB` | `6,150.0 MiB` (`1×`) | `1,193.3` | `41.9` |
| **HorizonKV (`O(1)`)** | `64K, B=1` | **`16,942.7 MiB`** | **`42.38 MiB` (`145.1×`)** | **`1,822.3` (`1.53×`)** | **`62.0` (`1.48×`)** |
| Teacher full-KV | `256K, B=1` | `42,036.1 MiB` (`41.05 GiB`) | `24,582.0 MiB` (`1×`) | `260.8` | `11.5` |
| **HorizonKV (`O(1)`)** | **`256K, B=1`** | **`16,943.5 MiB` (`16.55 GiB`, `-24.5 GiB`)** | **`42.38 MiB` (`580.0×`)** | **`1,597.6` (`6.13×`)** | **`58.6` (`5.10×`)** |
| Teacher full-KV | `128K, B=4` (`524K` tot) | `66,629.6 MiB` (`65.07 GiB`) | `49,176.0 MiB` (`1×`) | `544.2` | `21.2` |
| **HorizonKV (`O(1)`)** | **`128K, B=4` (`524K` tot)** | **`17,451.3 MiB` (`17.04 GiB`, `3.82×`)** | **`169.52 MiB` (`290.1×`)** | **`1,581.5` (`2.91×`)** | **`57.4` (`2.71×`)** |

- **Live Layerwise Flash NVMe `L4` Recall (`42.38 MiB` GPU KV, `0.000 MiB` Host RAM):**
  - **`256K` (`262,144` tokens, 8 depths):** **`8/8 (100.0%)` exact recall**, **`18.91 GiB` peak GPU** (vs `41.05 GiB` Teacher, saves `22.14 GiB`), `6.56 GiB` NVMe, **`298.4 tok/s` prefill** (faster than Teacher `260.8`), **`24.1 tok/s` decode (`2.10×` faster than Teacher `11.5`)**.
  - **`128K` (`131,072` tokens, 10 depths):** **`10/10 (100.0%)`**, `3.28 GiB` NVMe, **`638.8 tok/s` prefill** (faster than Teacher `603.9`).
  - **`64K` (`N=50` simultaneous random facts):** **`9/10 (90.0%)`**, `1.63 GiB` NVMe, `1,009.5 tok/s` prefill.

---

### 5. Dense GQA (`Llama-3.1-8B` & `Qwen2.5-7B`), Anti-Saturation, LongBench, RULER, & Prose KL

#### Dense GQA Peak RAM & Metal FlashDecode Speed ([`reports/phase7_llama31_8b_receipt.json`](reports/phase7_llama31_8b_receipt.json), [`reports/phase7_qwen7b_receipt.json`](reports/phase7_qwen7b_receipt.json))

| Model & Mode | Context / Sessions | Peak GPU RAM | GPU KV State (`Ratio`) | Prefill (`tok/s`) | Decode (`tok/s`) |
|---|---|---:|---:|---:|---:|
| `Llama-3.1-8B` Teacher (`bf16`) | `128K, B=1` | `32,846.0 MiB` | `16,388.0 MiB` (`1×`) | `506.6` | `11.4` |
| `Llama-3.1-8B` Teacher (`bf16`) | `128K, B=3` | `64,994.0 MiB` | `49,155.0 MiB` (`1×`) | `488.4` | `14.1` |
| **`Llama-3.1-8B` `HKV bf16`** | `128K, B=1` | **`15,812.9 MiB` (`2.08×`)** | **`56.61 MiB` (`289.5×`)** | **`1,280.0` (`2.53×`)** | **`26.4` (`2.32×`)** |
| **`Llama-3.1-8B` `HKV int4`** | `128K, B=1` | **`5,288.6 MiB` (`6.21×`)** | **`56.61 MiB` (`289.5×`)** | **`1,124.3` (`2.22×`)** | **`51.4` (`4.51×`)** |
| **`Llama-3.1-8B` `HKV int4`** | **`128K, B=3`** | **`5,288.0 MiB` (`12.29×`)** | **`169.84 MiB` (`289.4×`)** | **`1,131.3` (`2.32×`)** | **`44.4` (`3.15×`)** |
| `Qwen2.5-7B` Teacher (`bf16`) | `128K, B=5` | `50,977.6 MiB` | `35,842.2 MiB` (`1×`) | `517.8` | `2.9` |
| **`Qwen2.5-7B` `HKV int4`** | **`128K, B=5`** | **`4,915.3 MiB` (`10.37×`)** | **`141.15 MiB` (`253.9×`)** | **`1,567.8` (`3.03×`)** | **`55.9` (`19.28×`)** |

#### Anti-Saturation Stress Test: `500` Independent Random Facts at `64K` ([`reports/phase7_anti_saturation_receipt.json`](reports/phase7_anti_saturation_receipt.json), [`reports/phase8_nvme_l4_500_receipt.json`](reports/phase8_nvme_l4_500_receipt.json))

| Method (`Meta-Llama-3.1-8B-Instruct`, `T=65,536`, 20 probed depths) | GPU KV | `L4` Host RAM | `L4` NVMe | Prefill | `N = 50` | `N = 200` | `N = 500` |
|---|---:|---:|---:|---:|---:|---:|---:|
| Teacher full-KV (`bf16`) | `8,192.0 MiB` | `0 MiB` | `0 MiB` | `891.6 tok/s` | `100.0%` | `100.0%` | `95.0%` (`19/20`) |
| **`HKV+L4-NVMe` (`F_NOCACHE`, `B=16` box)** | **`56.6 MiB` (`145×`)** | **`0.000 MiB`** | `2,231.1 MiB` | **`1,226.1 tok/s` (`1.38×`)** | — | — | **`95.0%` (`19/20`)** |
| **`HKV+L4-RAM` (`50%` retrieval groups)** | **`56.6 MiB` (`145×`)** | `2,101.7 MiB` | `0 MiB` | `1,031–1,202 tok/s` | **`95.0%`** | **`90.0%`** | **`95.0%` (`19/20`)** |
| `HKV bf16` (strict `O(1)`, no `L4`) | `56.6 MiB` | `0 MiB` | `0 MiB` | `1,476–1,708 tok/s` | `0.0%` | `5.0%` | `0.0%` |
| `H2O-int8` / `Stream-PyramidKV-int8` | `56.3 MiB` | `0 MiB` | `0 MiB` | — | **`0.0%`** | **`0.0%`** | **`0.0%`** |

#### Official `THUDM/LongBench` (`Meta-Llama-3.1-8B-Instruct`, 6 Tasks, `n=20` per task)

All streaming baselines are matched to the exact same `~56 MiB` GPU KV budget. Excluding `2WikiMQA` (which shows high variance at `n=20`), `HKV+L4 bf16` averages **`57.78` vs `58.44` (`98.9%` of full-KV parity)** while `H2O-int8` averages `32.89` and `Stream-PyramidKV-int8` averages `26.51`.

| Method | GPU KV | `L4` Host (mean) | HotpotQA | 2WikiMQA | Qasper | MultiFieldQA | PassageRetr | RepoBench-P | **5-Task Avg (ex-2Wiki)** | **6-Task Avg** |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Teacher full-KV (`bf16`) | `O(T)` | `0 MiB` | `54.50` | `42.33` | `38.49` | `59.53` | `100.00` | `39.67` | **`58.44%`** | `55.75%` |
| **`HKV+L4 bf16`** | **`56.6 MiB`** | `282 MiB` | `52.83` | `59.83` | `37.88` | `57.19` | **`100.00`** | `40.98` | **`57.78%` (`98.9%`)** | `58.12%` |
| **`HKV+L4 int4`** | **`56.6 MiB`** | `282 MiB` | `43.33` | `48.17` | `34.16` | `50.55` | **`100.00`** | `46.59` | `54.93%` | `53.80%` |
| **`HKV bf16` (`O(1)`, no `L4`)** | **`56.6 MiB`** | **`0 MiB`** | `48.72` | `36.54` | `31.59` | `38.91` | `35.00` | `42.78` | `39.40%` | `38.92%` |
| `H2O-int8` (`K=706`) | `56.4 MiB` | `0 MiB` | `40.33` | `39.17` | `33.62` | `38.49` | `10.00` | `41.99` | `32.89%` | `33.93%` |
| `Stream-SnapKV-int8` | `56.4 MiB` | `0 MiB` | `28.68` | `28.38` | `23.73` | `44.68` | `10.00` | `32.19` | `27.86%` | `27.94%` |
| `Stream-PyramidKV-int8` | `56.4 MiB` | `0 MiB` | `33.68` | `25.33` | `23.63` | `34.51` | `5.00` | `35.74` | `26.51%` | `26.32%` |
| `StreamingLLM` (`W=432`) | `56.0 MiB` | `0 MiB` | `13.14` | `11.56` | `12.48` | `22.34` | `0.00` | `46.75` | `18.94%` | `17.71%` |

#### RULER (`16K → 128K`) & Strict `chunk=1` Prose KL / Perplexity (`2.3K → 32K`)

- **Llama-3.1-8B RULER (`16K / 32K / 64K / 128K`):** Teacher `91.7 / 94.5 / 100.0 / 100.0%` vs **`HKV+L4 bf16` `91.7 / 91.7 / 100.0 / 100.0%`** & **`HKV+L4 int4` `100.0 / 91.7 / 100.0 / 100.0%`** vs `Stream-PyramidKV-int8` & `H2O-int8` **`0.0%`**.
- **Llama-3.1-8B Strict `chunk=1` Prose KL & ΔPPL (`2.3K / 8K / 32K`, GPU-only `56.6 MiB`):**
  - `HKV bf16`: **`+0.17%` (`KL 0.0185`) / `+3.55%` (`KL 0.0685`) / `+4.29%` (`KL 0.0882`)**
  - `H2O-int8` (same budget): `+2.65%` (`KL 0.0595`) / `+8.51%` (`KL 0.1717`) / `+7.44%` (`KL 0.1679`)
- **Llama-3.1-8B `1,048,576`-Token Streaming Proof ([`reports/phase7_1m_proof_receipt.json`](reports/phase7_1m_proof_receipt.json)):** Flat `5.49 GiB` peak GPU RAM (`56.61 MiB` GPU KV = `2,315.2×` vs `128.00 GiB` full KV), `1,068.2 tok/s` prefill, `48.2 tok/s` decode *(stock Llama-3.1-8B native RoPE stops at `128K`)*.

---

## Architecture & Scientific Core

1. **Dual-Channel Exact Box-Centroid NVMe `L4` (`DC-Box`, [`palimpsest/mlx_x0/l4_archive.py`](palimpsest/mlx_x0/l4_archive.py), [`horizonkv/mla.py`](horizonkv/mla.py), [`horizonkv/torch_mla.py`](horizonkv/torch_mla.py)):**
   - Spills evicted `int8` K/V (or MLA `(c_KV, k_pe)`) in `B=16` packed blocks to NVMe using `F_NOCACHE` (macOS) / `posix_fadvise(POSIX_FADV_DONTNEED)` (Linux) for **`0.000 MiB` permanent host RAM**.
   - Stores one exact `[floor(min), ceil(max)]` bounding box per 16 tokens (`16×` smaller index file). Every query selects candidate blocks by taking the union of:
     - **Channel A (Exact Upper Bound):** $\text{UB}(q, b) = s_b (\max(q, 0) \cdot b_{\max} + \min(q, 0) \cdot b_{\min}) \ge \max_{i \in b} \langle q, \hat{k}_i \rangle$ (zero underestimation verified across `262,144` real pairs; guarantees isolated 1-token needles never get averaged out).
     - **Channel B (Box Midpoint Centroid):** $s_b \langle q, (b_{\min} + b_{\max}) / 2 \rangle$ (zero extra bytes on disk; eliminates high-variance noise-block bias on multi-token passages).
   - Reads only surviving blocks via coalesced / QD=16 parallel `pread` and expands exact top-K hits by `[-1..+4]` contiguous spans across block boundaries.
2. **Zero-Drift Layer-by-Layer Flash Prefill (`prefill_layerwise_l4` for GQA & `prefill_mla_layerwise_l4` for MLA):** Computes exact causal attention one layer at a time (`1/L` transient GPU memory), spilling cold `L4` blocks straight to NVMe and freeing the layer buffer immediately. This eliminates deep sliding-window prefill drift (`0/8 -> 8/8` on `Qwen3-30B` at `256K`; `2/8 -> 7/8` on `DeepSeek-V2-Lite` at `16K`).
3. **Single-Dispatch Fused Metal `int8` FlashDecoding ([`palimpsest/mlx_x0/flash_decode.py`](palimpsest/mlx_x0/flash_decode.py)):** Zero-copy flat `L2` packing + 8-warp Metal kernel (`~0.40 ms` across 32 layers of Llama-3.1-8B, max parity error `4.45e-4`).
4. **Optional Per-KV-Group Attention Tomography ([`palimpsest/compiler/allocate.py`](palimpsest/compiler/allocate.py)):** `horizonkv.attach(model)` works out-of-the-box with zero calibration on Qwen4, MLA, and GQA; an optional `12–18s` tomography pass further optimizes `L2`/`L4` allocation on dense GQA models without touching backbone weights.

---

## Reproduction Commands

```bash
# Run full self-contained unit & Metal/PyTorch parity suite (52 tests)
pytest -q

# 1. Qwen4-35B-A3B: Head-to-head Stock vs HorizonKV at 1,048,576 tokens + Cold 1M Resume
python scripts/42_eval_qwen4_35b_1m.py --stock-1m --tokens 1048576 --chunk-size 1024 --out reports/phase8_qwen4_35b_stock_1m_receipt.json
python scripts/42_eval_qwen4_35b_1m.py --benchmark-1m --tokens 1048576 --chunk-size 1024 --out reports/phase8_qwen4_35b_1m_receipt.json
python scripts/42_eval_qwen4_35b_1m.py --mem-compare

# 2. Phase-9 Proofs: Real-Tensor Offload H2H + Qwen4 32K/64K KL/PPL + Qwen3-30B 256K Layerwise NVMe
python scripts/44_eval_groundbreaking_proofs.py --offload-h2h --qwen4-kl --qwen3-256k --out reports/phase9_groundbreaking_receipt.json

# 3. Live DeepSeek-Coder-V2-Lite MLA Hardware Receipt (32K..128K B=4 + Layerwise Recall + Cold Resume)
python scripts/43_eval_deepseek_mla.py --out reports/phase9_deepseek_mla_receipt.json

# 4. PyTorch / CUDA DeepSeek MLA Persistent NVMe Benchmark (pass --device cuda on NVIDIA GPUs)
python scripts/bench_cuda_mla.py --device cpu --tokens 610000 --layers 1

# 5. Pure 48/48 Sparse MoE Qwen3-30B-A3B & 64K N=500 NVMe Anti-Saturation
python scripts/41_eval_qwen3_30b_moe.py --out reports/phase8_qwen3_30b_moe_receipt.json
python scripts/40_anti_saturation_benchmark.py --nvme-l4-only --densities 500 --out reports/phase8_nvme_l4_500_receipt.json
```

---

## Honest Scope & Tradeoffs

- **NVMe disk space & cold page-in latency:** In NVMe Direct-I/O mode, GPU KV (`10–56 MiB`) and permanent `L4` Host RAM (`0.000 MiB`) stay `O(1)`, while cold `int8` blocks live on NVMe SSD (`1.07 GiB` at `64K` MLA; `2.18 GiB` at `64K` Llama-3.1-8B; `6.56 GiB` at `256K` Qwen3-30B; `10.70 GiB` at `1M` Qwen4-35B). Cold queries pay an NVMe scan + page-in cost on cache refresh (`~18.9 ms/group` on GQA at `64K`; `381 ms` cold TTFT on `64K` MLA; `556 ms` cold TTFT on `1M` Qwen4). Pure `O(1)` no-disk mode remains available and beats eviction baselines on LongBench/RULER while obeying Shannon capacity limits under 50–500 incompressible random facts.
- **Active working-set cap per step:** Each decode step attends to a bounded active set (`~512–2,048` paged + hot tokens). Point retrieval, multi-hop QA, and cross-file coding lookups work at full-KV parity, whereas single-step global synthesis requiring dense simultaneous attention over tens of thousands of distinct symbols at once benefits from multi-step reasoning.
- **Backbone RoPE horizon & backend verification:** HorizonKV preserves exact RoPE positions; recall beyond a model's trained RoPE horizon (`>128K` on Llama-3.1-8B, `>16K` drop-off on 2.4B-active DeepSeek-Coder-V2-Lite) reflects the frozen weights. All MLX hardware receipts were measured on Apple Silicon (M5 Max 128 GB unified memory); the PyTorch/CUDA MLA backend (`horizonkv/torch_mla.py`) is unit-tested and CPU-parity-verified at 610K tokens and ready for independent CUDA GPU wall-clock replication.
