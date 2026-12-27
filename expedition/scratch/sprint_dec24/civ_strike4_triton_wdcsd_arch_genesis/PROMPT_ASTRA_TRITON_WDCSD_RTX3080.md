# Civilization AI Breakthrough #2 (RTX 3080 GPU): Fused Triton Sparse WD-CSD / Arch-Genesis v5 Post-Transformer Attention Kernel

You are working in `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike4_triton_wdcsd_arch_genesis`.
Python environment: `$HOME/.venvs/aletheia-gpu/bin/python3 -I -B` (PyTorch + Triton + CUDA on RTX 3080 Laptop 8 GiB, `HF_HUB_OFFLINE=1`).

## Hardware & Safety Guard (`K-06` — MANDATORY)
- You are the SOLE owner of the RTX 3080 GPU right now. Acquire/wrap heavy GPU runs cleanly and ALWAYS guarantee before exiting:
  - `torch.cuda.empty_cache()`, `torch.cuda.memory_allocated() == 0`,
  - `nvidia-smi --query-gpu=memory.used --format=csv,noheader` < `50 MiB` (ZERO orphaned background Python processes!).
- All wall-clock energy telemetry MUST use real 100 Hz NVML (`nvml_avg_power_w`, `energy_j_per_step`, `energy_ms_per_step`) with disclaimer `UNCONTROLLED_LAPTOP_NOT_CLAIMED` (ambient/thermal/fan uncontrolled).

## Scientific Mission
In our prior `Arch-Genesis v5` / `CDQI` / `WD-CSD` investigations (`$HOME/Projects/expedition/scratch/sprint_dec24/` — locate any existing `wd_csd` / `arch_genesis` / `cdqi` scripts via `find`/`rg` to reuse exact definitions!), we established that **exact or certified-bound cluster-pruned attention** (Walsh-Hadamard / spherical-cone / block-centroid Cauchy-Schwarz upper-bound pruning on normalized KV blocks!) eliminates **`90-96%` of KV blocks** in long-context attention with near-zero output distortion — YET uncompiled Python/PyTorch overhead ran at `0.50x` (slower than FlashAttention/SDPA!).

Your mission is to break through that wall on REAL consumer silicon (**RTX 3080 8 GiB Laptop**) by building a **REAL FUSED TRITON CUDA KERNEL** (`deliverable/triton_wd_csd_attn.py`) that delivers **true wall-clock AND true NVML energy speedup** over PyTorch FlashAttention-2 / `F.scaled_dot_product_attention` at long contexts (`T = 1024, 2048, 4096, 8192, 16384, 32768`) WITH mathematically sound error certificates AND real-model KV-cache validation!

## Required Engineering & Verification Steps

### 1. Exact Mathematical Formulation & Two-Stage Certified Fused Triton Kernel (`deliverable/triton_wd_csd_attn.py`)
Design and compile a clean, single-pass or two-stage fused Triton kernel for long-context decode (`B=1..4, H_q, H_kv (GQA!), T_kv = 1024..32768, D = 64, 128`):
- **Block Geometry Representation (Online-Updatable in $O(1)$ per token!):**
  Partition KV cache into blocks of size $B_k \in \{32, 64\}$ (optionally clustered / routed or contiguous + online-clustered with explicit routing cost included in wall-clock timing!). For each block $m$, store only:
  - Block key centroid $\mu_m \in \mathbb{R}^D$,
  - Exact Euclidean block radius $r_m = \max_{j \in m} \|k_j - \mu_m\|_2$ (exact Cauchy-Schwarz upper bound: $\max_{j \in m} \langle q, k_j \rangle \le \langle q, \mu_m \rangle + \|q\|_2 \, r_m$, with optional tighter directional/PCA-cone or Hadamard-projected bound!),
  - Optional block value-norm bound $v^{\max}_m = \max_{j \in m} \|v_j\|_2$ for exact **certified output-norm error bound** $\varepsilon_{\text{cert}}$ (so skipping block $m$ has a mathematically proven upper bound on $\|\hat o - o_{\text{exact}}\|_2$!).
- **Stage 1 (Fused Triton Block-Screener) + Stage 2 (Fused Triton Sparse Flash-Decode Kernel):**
  - Stage 1 screens all $M = T / B_k$ blocks in a single fused Triton kernel using exact upper-bound pruning (`ub_m < max_lb - tau` OR certified tail-mass budget $\varepsilon$, always preserving the **BOS sink block** — directly converging with our Apple Silicon ANE discovery that the first 4 BOS tokens carry massive outlier mass!! — and the **recent local window**!), outputting compact active block indices without CPU-GPU sync!
  - Stage 2 executes a **fused Triton online-softmax GQA Flash-Decode kernel** looping ONLY over the active blocks (`M_active << M`), loading `K`/`V` directly in `BF16`/`FP16` (and optionally testing `INT8` / `INT4` KV cache compression if cleanly supported!) with `FP32` online-softmax accumulation!
- **ZERO-CHEATING ACCOUNTING (`SOP-25`):**
  - Benchmark **END-TO-END wall clock** (Stage 1 screening + active-list compaction + Stage 2 sparse attention, INCLUDING all metadata overhead!) vs:
    1. PyTorch `F.scaled_dot_product_attention` (exact dense Flash/Math/MemEfficient backend — report which backend PyTorch chose!),
    2. Dense Triton Flash-Decode baseline (same block size, same tuning, 100% blocks active — cleanly separating kernel efficiency from sparsity gain!).

### 2. Real-Model KV-Cache Validation (NOT Synthetic Gaussian Only!)
Extract REAL multi-layer GQA `Q, K, V` tensors (and BOS + long-context WikiText-2 / code / long-document prompts up to `T = 4096, 8192, 16384`) from at least TWO real locally cached open-weight models (check `$HOME/.cache/huggingface/hub/` offline — e.g., `Qwen3.5-9B`, `Spark-X2.6-4B`, `Nanbeige4.3-3B`, `Gemma-4-E4B-it`) AND run synthetic needle-in-a-haystack / clustered-long-context scaling up to `T = 32768`:
- Measure on REAL model KV caches:
  - **Exact Active-Block Sparsity (%)** (with BOS-sink protection ON vs OFF — directly test whether BOS-sink preservation prevents catastrophic attention collapse!),
  - **Exact Attention Output Error** (relative L2 error, cosine similarity, max logit error, end-to-end **KL divergence (nats)**, **Top-1 token agreement (%)**, and **Perplexity** vs exact dense BF16 attention!),
  - **Needle-in-a-Haystack Retrieval Recall** at `T = 8192, 16384, 32768` (`100%` needle retention test — proving our Cauchy-Schwarz upper-bound screener NEVER drops a high-dot-product distant needle, unlike naive sliding-window or top-centroid heuristics!!),
  - **Matched Null / Adversarial Control:** Test on **isotropic random Gaussian keys** (where cluster radii $r_m$ are large and pruning MUST gracefully refuse to prune / fall back rather than silently corrupt output!) AND **worst-case planted-needle opposite-centroid keys**!
  - **Real Wall-Clock Speedup (`ms`, `×` vs PyTorch SDPA & vs Dense Triton)** AND **100 Hz NVML Energy (`J/decode-step`, `×` energy reduction)**!

### 3. Independent Exact Reference & Clean Seal (`deliverable/`)
- `deliverable/triton_wd_csd_attn.py`: Clean, reusable Triton module + Python API.
- `deliverable/verify_wd_csd.py`: Independent FP64/FP32 exact mathematical oracle checking:
  - Exact Cauchy-Schwarz bound validity (`actual_max_dot <= ub_m + 1e-5` on `100%` of blocks!),
  - Certified output error bound validity (`actual_l2_err <= cert_bound` on `100%` of certified runs!),
  - `100%` needle-in-a-haystack recall at `T = 8K, 16K, 32K`,
  - `3x R4` CPU determinism on the exact Cauchy-Schwarz certificate math (`-I -B`, `-I -O -B`, `-I -B -W error`).
- `deliverable/BENCH_RESULTS.json` & `deliverable/BENCH_RESULTS.csv` & `deliverable/SHA256SUMS`.
- `deliverable/FINDINGS_WD_CSD_TRITON.md` (`<=42` lines) reporting:
  - Exact wall-clock latency (`ms`) and speedup (`×`) vs PyTorch SDPA and vs Dense Triton at `T = 1K, 4K, 8K, 16K, 32K` (with exact sparsity % and NVML `J/step`!),
  - Real-model KV-cache fidelity (`KL`, `Top-1 %`, `PPL`, relative L2) with BOS-sink ON vs OFF,
  - Needle-in-a-haystack recall (`%`) and isotropic-null graceful-degradation verdict,
  - Exact Cauchy-Schwarz certificate pass rate (`100%`), `POST_EXIT_VRAM_MIB < 50`, and `SHA256SUMS` count.

Verify EVERY number on the live RTX 3080, kill/free all GPU memory before exiting (`nvidia-smi` < `50 MiB`), and seal `deliverable/SHA256SUMS`.
