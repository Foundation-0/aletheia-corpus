# Track S186b (Silqing V2.1 — Strict Pareto Fusion of V1 Fast `sm_86` Hot Kernels + V2 Verified Upgrades) Architecture Specification

- **Target Model:** `thinkingmachines/Inkling-2-Mini` (`24` layers, loop `[6, 18)`, `128` experts top-`8`, `hidden=2304`, `moe_inter=1152`, `vocab=200058/201024`, `bos_token_id=None`, `eos_token_id=200006`).
- **Hardware Envelope:** `RTX 3080 Laptop GPU (8 GiB, sm_86, 48 SMs)` + `Intel Core i9-11900H (8C/16T AVX-512 VNNI + VPOPCNTDQ)`.
- **Zero-Repack Pack Reuse (`0.0 s`):** Strictly mounts immutable Stage-2 pack `$HOME/hf-releases/staging-silqing-1.0/inkling2_formb.slqi` (`12,067,738,528 B`, SHA256 `87457ec564907865a9a1ec49711c2e3a36d0451eaad814fd36768b44a3a0b1bf`). `track-s185*`, `track-s186-silqing-v2/`, and `staging-silqing-1.0/` remain strictly immutable.

## V2.1 Surgical Pareto-Fusion Architecture

### 1. Retained Fast `sm_86` Hot Kernels (`Track S185b` V1) + Zero-Regression Fusion (`Track S186` V2)
- **Hot MoE Dispatch (`B=1` & `B=16`):** Keeps V1's fast single `IMMA K=64` `hot_b2` bucket (`cnt in [2..8]`) + `hot_b3` (`cnt >= 9`) and `b_star = 6`, `max_cpu_jobs = 128` crossover, avoiding V2's `dp4a_core` bucket split and `unpref_gc` PCIe explosion.
- **`18 MiB` `d_s2_work_` Ping-Pong Layout (`2 x 7 MiB` + `4 MiB` meta):** Preserves `1596` hot VRAM slots (`<= 6.2 GiB` VRAM cap) and uses score-gated `B=1` top-2 cold prefetch (`p223a_b1_topk_union_sm86` rank `t == 0` plus optional 2nd cold candidate iff `t < 6u` in sorted score order) so `B=1` eliminates multi-cold PCIe stalls (`cold_stall_frac <= 0.35`) without flooding `stream_dma_`.
- **V2 Precision & Dense Speedups Retained:** Non-FMA `__fmul_rn` + fused FP32 KV write inside `inkling2_qkv_norm_kv_write_sm86`, `gemm_b16_bf16_pair_splitk_mma_sm86` (`144` blocks across `48` SMs for `attn_oproj`), `gemv_b1_bf16_4row_sm86`, `inkling2_vec_add2_copy_sm86` / `inkling2_vec_add2_pair_sm86`, `unpack4_nib32_prmt_dev`, and concurrent `stream_d2h_` + Q22 quantization.

### 2. Hybrid `i9 AVX-512` Cold Path (`silqing_avx512.c`)
- Retains V2's `#33207` carry-free `[1..127]` SWAR two's-complement negation (`silqing_swar127_negate_u64`, strictly a `selftest-contract-only` helper on `[1..127]`, while runtime `dpbusd` GEMVs handle full signed INT8 including `0x00`), single-cycle unpack/add `silq_reduce4_dp_pair` (eliminating `_mm256_hadd_epi32`), and `Phase A` (`grp_row_start`) + `silq_quant_act22_h4_groups` AVX-512 quantization for batched `n_active_toks > 1` (`B=16`).
- Retains V1's fast scalar `silqing_quant_act22_h4_c` for `n_active_toks == 1` (`B=1`, avoiding AVX-512 frequency downclocking), `VPOPCNTDQ` SECDED check, zero-false-sharing `Stage B2` for multi-job batches, and 8-thread `Stage B2` SwiGLU + exact `silqing_quant_act22_h4_c_groups` parallelization on single-job `B=1` layers.

### 3. `KG-SQB2` Memory Intelligence (`ClassLRU CRF(128)` + `cpu_share` + `Monna 2^7`)
- Retains V2's continuous exponential `CRF(half_life=128)` via `crf_decay_rate(128u)` in `begin_hyst2_layer()` (with `crf_8tier_mult` retained as a `selftest-contract-only` discrete curve helper), `128`-bit `cpu_share_ghost_` zero-slot single-hit filter, and `max_batch_bypass_` on top of `P231a` Monna $2^7 = 128$ ultrametric ball cohesion (`Kirchhoff == 0`).

### 4. `KG-SQB3` Mathematical Loop (`Double-GS QR S97` + Contractive `K=5` + `LoopCD-Hidden` + `Goodfire d_2027` + `P233c`)
- Retains V2's explicit `RAW_LOOP` baseline (`mode=0`), FP64 QR-orthonormalized `Q_keep` (`2304 x 64`), double Gram-Schmidt `riccati_cayley_extrap_f32_sm86` (`s97_leak <= 1e-6`, `p>=4` total contraction `rho_hat < 0.618034`), pre-coda `loopcd_hidden_extrap_f32_sm86` (`9.2 KiB`, `Goodfire` outlier channel guard `|h| > 8*rms`), and quantile-calibrated `p233c_outlier_safe_halt_sm86` with zero overhead on fixed `K=1`/`K=3` paths when `omega_k1 == 0`.
