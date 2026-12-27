# SOP-25 Inversion — Certified AABB + Value-Weighted Sparse Attention on REAL Pretrained LLMs (RTX 3080 Triton)

## The Exact Obstruction Just Proved in Round 1 (`civ_strike4_triton_wdcsd_arch_genesis`)
Read `../civ_strike4_triton_wdcsd_arch_genesis/deliverable/FINDINGS_WD_CSD_TRITON.md` and `../civ_strike4_triton_wdcsd_arch_genesis/deliverable/triton_wd_csd_attn.py` first!

Round 1 proved TWO huge facts on this RTX 3080 Laptop GPU:
1. The fused Triton `WD-CSD` kernel achieves **`6.72×` real wall-clock speedup and `6.71×` NVML energy reduction at `T=32K`** over PyTorch Flash SDPA (`6.31×` over Dense Triton) on clustered caches with `192/192` (100%) needle recall and `100%` FP64 bound verification.
2. **The Real-Model Obstruction (`SOP-25`):** On real `Qwen2.5-0.5B` and `Qwen2.5-1.5B` KV caches at `τ = 18` (`exp(-18) ≈ 1.5e-8`, 35,000× tighter than BF16 noise!), Euclidean-ball grouped screening pruned `0.000%` of blocks — AND even exact per-head oracle block maxima only allowed `1.47–5.13%` pruning at `τ = 18`!

## Your Mission (Crack Real-Model Certified Sparse Attention Wide Open!)
Diagnose AND solve the real-model certified pruning wall on **REAL pretrained LLMs** (`Qwen2.5-0.5B`, `Qwen2.5-1.5B`, and if VRAM fits in BF16/FP16 on 8 GiB RTX 3080, `Qwen3.5-4B` or `Spark-X2.6-4B` or `Gemma-4-E4B-it` from local HF cache — check `$HOME/.cache/huggingface/hub/` first, `HF_HUB_OFFLINE=1`!).

### Stage 1 — Exact Diagnostic Tomography on Real KV Caches (Must Run First!)
On real `Qwen2.5-0.5B` and `Qwen2.5-1.5B` WikiText-2 / long-context KV caches (`T = 4096, 8192, 16384`):
1. Measure the **EXACT Oracle Block-Pruning Frontier** across certified mass-error budgets `ε ∈ {1e-2, 5e-3, 1e-3, 1e-4, 1e-6}` (and equivalent logit-gap margins `τ ∈ {6, 8, 10, 12, 14, 18}`), BOTH:
   - **Per-head** vs **GQA-grouped** (remember: GQA takes worst-case over all query heads sharing a KV head — measure how much pruning GQA grouping costs vs per-head!).
   - **Temporal contiguous blocks (`B = 64` and `B = 16` or `B = 32`)** vs **Pre-RoPE / Semantic-Clustered Blocks** (does RoPE rotation destroy contiguous block tightness?).
   - **4 Exact Certified Upper Bounds** (ZERO heuristic drops — every bound must be 100% mathematically guaranteed `>= max_{t ∈ b} q·k_t`!):
     - **(a) Euclidean Ball:** `q·μ_b + ||q||_2 * r_b` (Round 1 baseline)
     - **(b) Axis-Aligned Bounding Box (AABB / Box-Bound):** store `(μ_b, h_b)` where `μ_b = (k_max + k_min)/2`, `h_b = (k_max - k_min)/2 >= 0` -> exact upper bound `q·μ_b + |q|·h_b`! (Exploits massive channel anisotropy & outlier channels in real LLMs at identical `O(d)` cost!)
     - **(c) Hybrid / Value-Norm-Weighted Exact Tail Bound:** bound actual output L2 perturbation `||o_exact - o_sparse||_2 <= (sum_{b dropped} n_b * exp(U_b - L_global) * V_max_b) / Z_lower` (or exact softmax-mass budget `sum_{b dropped} n_b * exp(U_b - L_global) <= ε * Z_lower` using exact `Z_lower` from BOS + local window + kept blocks — NOT single-block `exp(-τ)`!).
     - **(d) Exact 2-Subblock / Low-Rank Residual or Pre-RoPE AABB** if contiguous post-RoPE AABB is still too loose!
2. Measure **EXACTLY** how much gap comes from:
   - `(1)` Over-conservative `τ = 18` vs BF16-matched certified output error budget `ε ∈ {1e-3, 5e-3, 1e-2}` (`Mean rel L2`, `KL nats`, `Top-1 %`, `WikiText-2 PPL`)
   - `(2)` GQA-group worst-casing vs per-head screening
   - `(3)` Euclidean ball slack vs AABB (`q·μ_b + |q|·h_b`) slack vs Oracle
   - `(4)` Contiguous block size `B = 64` vs `B = 16 / 32` (smaller blocks shrink RoPE phase spread inside each block!)
   - `(5)` BOS-sink protection (`block 0`, first 4 tokens) + local window (`W = 128`).

### Stage 2 — Fused RTX 3080 Triton Kernel for the Winning Certified Bound (`triton_aabb_csd_attn.py`)
Take the strongest mathematically certified bound from Stage 1 (e.g., fused per-head or GQA-aware **AABB `q·μ_b + |q|·h_b`** + exact certified tail-mass budget `ε` with optimal block size `B` and BOS+window protection):
1. Implement the **fused Triton kernel** on RTX 3080 (with incremental O(1) metadata update per decode step, screening, compaction, sparse Flash decode, and exact merge).
2. Benchmark **LIVE ON RTX 3080** (via `host_resource_guard.py` / clean GPU hygiene, `POST_EXIT_VRAM_MIB < 50`):
   - **Real pretrained LLM KV caches (`Qwen2.5-0.5B`, `Qwen2.5-1.5B`, and a 3rd local model if cached/fits in 8 GiB VRAM)** at `T = 4096, 8192, 16384, 32768`:
     - Wall-clock ms per layer/step (`CUDA graph` or clean synchronized timing) vs PyTorch Flash SDPA AND Dense Triton!
     - Actual % blocks pruned on REAL model caches!
     - NVML energy (`J/step`, explicit sensor/wall-power disclaimer!)
     - Full teacher-forced WikiText-2 fidelity (`Mean rel L2`, `Cosine`, `Max logit Δ`, `KL nats`, `Top-1 %`, `PPL` vs exact FP32/BF16 baseline) across `ε ∈ {1e-4, 1e-3, 5e-3, 1e-2}`!
     - **100% Needle-in-a-Haystack Recall** on real-model-scale caches (`8K / 16K / 32K`) + **Gaussian/Isotropic Null Control** (proving zero false drops when no structure exists)!
     - **100% FP64 Exact Bound Certification Audit** (zero violations across ALL checked head-blocks!).

### Stage 3 — Honest Law-4 Verdict (Breakthrough OR Exact Fundamental Law!)
- **If AABB + exact mass-budget `ε` + optimal block size `B` unlocks BOTH real-model pruning (`>40–85%`) AND true RTX 3080 wall-clock speedup over PyTorch Flash SDPA AND Dense Triton with `< 0.005` KL / `>=98%` Top-1 / `100%` needle recall:** seal the complete kernel, receipts, and `FINDINGS_AABB_REAL_MODEL.md` (`<=42` lines) as a headline breakthrough!
- **If real pretrained Transformers hit a hard fundamental oracle ceiling even under exact per-head AABB + `ε = 1e-2`:** quantify the **EXACT oracle-vs-bound Pareto curve** across every layer/head (distinguishing retrieval/induction heads that prune `80–95%` from diffuse/aggregation heads that cannot be pruned without KL loss!), prove the exact **Layer/Head Heterogeneity Law**, and test whether **per-head dynamic certified sparse attention** (pruning the high-sparsity heads while running dense on diffuse heads!) still wins real wall-clock speedup!

## Mandatory Hygiene & Environment
- Python venv: `[REDACTED_SECRET:unix_home_path]/.venvs/aletheia-gpu/bin/python3 -I -B` (`HF_HUB_OFFLINE=1`, `PYTORCH_CUDA_ALLOC_CONF=expandable_segments:True`, `PYTHONDONTWRITEBYTECODE=1`).
- Wrap GPU scripts cleanly; verify `nvidia-smi` returns `< 50 MiB` VRAM on exit and record `POST_EXIT_VRAM_MIB`.
- Produce `deliverable/` with: `triton_aabb_csd_attn.py`, `tomography_real_kv.py`, `bench_real_models.py`, `verify_aabb_bounds.py`, `METHODS.md`, `FINDINGS_AABB_REAL_MODEL.md` (`<=42` lines), JSON/CSV receipts, and `SHA256SUMS` (verified via `sha256sum -c`, `0` `__pycache__`, `0` `/home/` paths, `0` em-dashes, `0` internal IDs).
