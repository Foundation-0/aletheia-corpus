# Fused `sm_86` Triton Certified Zero-Violation KV-Cache Decode Kernel (`WD-CSD` Decode Engine)

- **Strict `H4=0`:** Non-Claude worker (`gpt-6.3-astra --thinking ultra`).
- **Environment:** **CPU-ONLY (`CUDA_VISIBLE_DEVICES=""`)!** ZERO CUDA runtime execution or GPU initialization (GPU is reserved for sequential host-guarded runs). Use offline Triton `sm_86` compilation (`triton.compile` / `GPUTarget("cuda", 86, 32)`) for PTX/spill inspection and `TRITON_INTERPRET=1` + FP64 CPU reference for mathematical exactness!
- **Output Directory:** `$HOME/Projects/expedition/scratch/sprint_dec24/wd_csd_triton_decode/`

## Scientific Context (Read ONLY These Two Compact Files First)
1. `$HOME/Projects/expedition/scratch/sprint_dec24/frontier_multiplier/wd_csd_engine/FINDINGS.md`
2. `$HOME/Projects/expedition/scratch/sprint_dec24/frontier_multiplier/wd_csd_engine/wd_csd_calibrator.py`

In short: Kubo-Ando Operator Geometric Mean Congruence (`WD-CSD`: `M* = Sigma_Q^{-1} # Sigma_{K|C}`, `(q', k') = (L_q q, L_k_inv k)`, exact dot-product invariance `q'^T k' = q^T k`) already achieves **62.7%–78.9% mathematically certified zero-violation KV cluster pruning** on real `Dory-2.0-4B-BF16` (`D=128`, NoPE) and `Qwen2.5-0.5B` (`D=64`) weights!

## Engineering Objective: Build the World's First Certified 0-Violation Fused `sm_86` Triton KV-Decode Kernel
Design, prove, offline-compile for `sm_86` (RTX 3080 Mobile, 8 GiB VRAM, `100 KB` SMEM, `65536` regs/SM), and exhaustively CPU-verify a drop-in two-stage fused Triton decode kernel (`fused_wd_csd_decode.py`) for long-context autoregressive LLM decoding (`B_q = 1` or small batch, `H_q` query heads with GQA `H_kv` KV heads, `D in {64, 128}`, `N = 2048 .. 131072`, cluster size `B_c in {32, 64}`):

1. **Exact Two-Stage Certified Decode Architecture (Zero-Violation Guarantee):**
   - **KV Cluster Index Metadata (Compact O(N/B_c)):** Each cluster `c` of `B_c` tokens stores FP32 centroid `mu_c [H_kv, C, D]`, FP32 exact Euclidean ball radius `r_c [H_kv, C]`, optional FP32 bounding-box half-width `b_c [H_kv, C, D]` (tighter `min(ball, box)` enclosure!), and optional per-head constant key-bias term `b_k [H_kv, D]` (exact `b_k` bias decoupling: `q^T(k_0 + b_k) = q^T k_0 + q^T b_k`, zero variance contribution!).
   - **Stage 1 — Fused FP32 Certified Cluster Screener (`_wd_csd_screen_kernel`):**
     - Computes exact FP32 upper bound `UB(q, c) = q'^T mu_c + min(||q'||_2 * r_c, |q'|^T b_c) + safety_eps` AND exact FP32 lower bound `LB(q, c) = q'^T mu_c - min(||q'||_2 * r_c, |q'|^T b_c) - safety_eps` (strictly in **FP32** — NEVER BF16, preventing K8 tie-drift violations!).
     - Finds certified active threshold `tau = max_c LB(q, c) - log_eps_budget` (exact softmax mass pruning threshold: any cluster with `UB(q, c) < tau` is mathematically guaranteed to contribute `< eps_total` to attention mass — e.g. `tau = max_c LB(q, c) - 15.0` or `-18.0`, guaranteeing total pruned softmax probability mass `<= N * exp(-margin)`!).
     - Emits compact active cluster list `active_ids [B, H_q, C_max]` + `active_count [B, H_q]` (ZERO `torch.nonzero` / ZERO CPU-GPU sync!).
   - **Stage 2 — Fused Sparse KV-Cluster FlashDecode (`_wd_csd_sparse_flash_decode_kernel`):**
     - Iterates ONLY over `0 .. active_count[b, h] - 1` (skipping pruned KV clusters completely from HBM reads!), loads raw `K_c, V_c` (supporting both **BF16/FP16** AND **INT8 per-cluster/per-token quantized KV**!) only for surviving clusters!
     - Accumulates `q^T k` **strictly in FP32** (K8 precision lock!) with online FlashAttention `m_i, l_i, acc_i`, using `safe_m = tl.where(next_m == -float("inf"), 0.0, next_m)` (eliminating `exp((-inf)-(-inf))=NaN` head poisoning!).
     - Supports optional Split-K reduction (`_wd_csd_splitk_reduce_kernel`) for high SM utilization on `sm_86` (`48 SMs`) when `B=1, H_q <= 32, N >= 8192`!
     - Supports **ZERO-FLOP Offline-Folded `WD-CSD`** (both NoPE full-matrix `L_q, L_k_inv` AND RoPE-equivariant post-QK-Norm diagonal gain folding `gamma_q' = c * gamma_q, gamma_k' = c^{-1} * gamma_k`!).

2. **Rigorous Verification & Proofs (ALL CPU-ONLY!):**
   - `DESIGN_AND_BOUNDS.md`: Exact derivation of (a) certified softmax output L_inf / L_1 error bound `||o_sparse - o_dense||_inf <= 2 * delta_mass` as a closed-form function of `margin = log(N / delta_mass)`, (b) exact `sm_86` HBM bandwidth roofline model comparing dense BF16 decode vs `WD-CSD` BF16 & INT8 sparse decode at `N = 8K, 32K, 64K, 128K` for `Dory-2.0-4B` (`H_q=32, H_kv=8, D=128`), and (c) explicit Hopper safety (`FLA_TILELANG=0` guard, Triton >= 3.7.1).
   - `test_wd_csd_decode_cpu.py`: Zero bare `assert`s! Must verify under `TRITON_INTERPRET=1` + `$HOME/.venvs/aletheia-gpu/bin/python3` in ALL 3 R4 modes (`-I -B`, `-I -O -B`, `-I -B -W error`, byte-identical stdout!):
     1. Exact `0` bound violations across 200 randomized + adversarial + near-tie + extreme-outlier + all-`-inf` + non-contiguous + `N` non-multiple of `B_c` + GQA (`H_q=32, H_kv=8`) cases!
     2. Exact softmax output parity `||o_sparse - o_dense||_inf <= 1e-4` (at `margin=15`) and `<= 1e-6` (at `margin=20`) in FP64 & BF16!
     3. Offline `sm_86` Triton compilation (`GPUTarget("cuda", 86, 32)`) PASS for ALL kernels (`screen`, `sparse_flash_decode`, `splitk_reduce`), reporting exact register counts, **ZERO spills**, and shared memory bytes (`<= 99 KB`)!
     4. Real-weight end-to-end CPU benchmark using real `Dory-2.0-4B-BF16` L5 NoPE weights (`$HOME/hf-releases/Dory-2.0-4B-CrystalSpec-v2/` or cached safetensors if readable, else synthetic realistic `D=128` correlated KV + needle-in-a-haystack passkey cluster proving `100%` needle retention while pruning `>70%` of clusters!).
     5. Include a clean GPU benchmark script `bench_wd_csd_decode_gpu.py` (wrapped cleanly for `host_resource_guard.py`, `EXIT_VRAM_MIB < 50`, NVML power/energy hooks) ready to run on RTX 3080 right after Stage-3 finishes!
   - Seal `SHA256SUMS` covering all files in `wd_csd_triton_decode/` (`sha256sum --check SHA256SUMS` PASS).
   - Write a crisp `<=25L` receipt to `$HOME/Projects/expedition/scratch/sprint_dec24/wd_csd_triton_decode/WD_CSD_TRITON_ASTRA63_RECEIPT.md`.
