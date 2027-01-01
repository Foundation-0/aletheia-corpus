# Changelog

All notable changes to **Kumiko Runtime (`krt`)** are documented in this file.

The format is based on [Keep a Changelog](https://keepachangelog.com/en/1.1.0/), and this project adheres to [Semantic Versioning](https://semver.org/spec/v2.0.0.html).

## [Unreleased]

## [5.0.0] - 2027-01-01

### License — Full Open-Source Release (Standard MIT License)
- **Fully Open-Source under the Standard MIT License (`SPDX-License-Identifier: MIT`)**: Removed the `MITNC-1.0` (`MIT + NO CLAUDE`) restriction completely and returned `kumiko-runtime` (CUDA/C++17/Rust/Python source code, Lean 4 formal proofs, lookup tables, figures, and documentation) to the standard OSI-approved **MIT License**.

### Added
- **Zero-Polar `MODE_E_ZP4` (`rt_mode = 5`) & Zero-Unpack Fused ZP4 Prefill (`--weight-mode auto|zp4`)**: Eliminates BOTH Polar planes (`ps` and `neg`), Huffman LUTs, and inner-loop escapes completely on `1.50 / 2.00 bpw` checkpoints via the exact odd-lattice identity $w = (2u - 15) + \Delta w_{\text{outlier}}$ ($u \in [0..15]$, fixed `8,208 B/tile`, `99.995%` zero-outlier on `2.00 bpw`), backed by `pclq_rt_repack_to_zp4_cpu`, `k_krt_streamk_zp4_m1` (`32 warps/SM`, `0` stack / `0` spill), fused Tensor Core `k_krt_streamk_zp4_tc_mbatch` (`M = 2..16`), `k_krt_unpack_zp4_nk`, and zero-`d_w_unpack` fused `k_krt_igemm_v5_fused_zp4_128x64_k64` (`csrc/krt_fitq2_igemm_v5.cuh`, `max_diff = 0.0`).
- **Pure-Bit `MODE_F_FITQ2` (`rt_mode = 6`, `2.008 bpw` Direct-INT8 SoA `16×16` Engine)**: Added pure-bit exact integer `2.008 bpw` codec and fused kernels in `csrc/krt_fitq2_igemm_v5.cuh` + `krt/pclq_rt_format.py` (`pack_fitq2_2b_cpu` / `decode_fitq2_2b_cpu`), including `64×128` half-tile `M=1` Stream-K (`k_krt_streamk_fitq2_m1`), fused `M=2..16` INT8 TC speculative verify (`k_krt_streamk_fitq2_tc_mbatch`), and zero-unpack pure-INT32 `128×128` multi-projection Prefill IGEMM (`k_krt_igemm_v5_fused_fitq2_rowsc_multi_128x128_k64`).
- **Fused On-the-Fly Tensor Core `mma.m16n8k32.s8` Speculative/Batched Decode (`M = 2..16`) & Multi-Branch Tree Drafting**: Replaced scalar `dp4a` loops in `M = 2..16` `MODE_D_NP4P1`, `MODE_E_ZP4`, and `MODE_F_FITQ2` Stream-K with unified 4-warp Tensor Core `k_krt_streamk_{np4p1,zp4,fitq2}_tc_mbatch` (0 DRAM unpack, 0 stack/spill, analytical `sk_partials` bounds clamping) + `BM = 16` single-pass Q4/INT8 LM-Head + zero-VRAM `MultiBranchTreeDrafter` wired into both `KumikoRuntime` and `krt-serve` (`--speculative auto|tree|ngram|none`) with collision-free in-place `krt_engine_compact_kv_slots` KV compaction.
- **`K_STAGE = 64` 2-CTA/SM Prefill IGEMM (`k_krt_igemm_v4_128x64_k64`), Fused Layer-Tail Prep & Race-Free Async Overlap (`KrtPrefillAsyncPipe`)**: Halved `__syncthreads()` barriers, eliminated idle `B`-load threads via 2-bit XOR-swizzled 3-stage `cp.async.cg` (16 `mma`/barrier in 36 KB SMEM = 2 CTAs/SM), fused 51 inter-layer residual+prep round-trips in prefill, and persisted cross-chunk event tracking on `KrtEngine`.
- **Blackwell `sm_120a` Native MXFP4 (`e2m1`) Prefill GEMM Primitive**: Added architecture-guarded `mma.sync.aligned.kind::mxf4.block_scale.scale_vec::2X.m16n8k64.row.col.f32.e2m1.e2m1.f32.ue8m0` kernel (`k_krt_gemm_mxfp4_128x64_sm120a`, `launch_krt_mxfp4_gemm_bf16`, `launch_krt_quant_bf16_to_mxfp4_e2m1`, and CPU bit-exact `e2m1` codec) plus `scripts/bench_krt_v5_5070ti.py`.
- **Zero-Stack & Deferred-Lockstep `MODE_D_NP4P1` (`rt_mode = 4`)**: Eliminated `112 B / 144 B / 80 B` local-memory stack frames and `4 B` register spills; replaced `s_ps4[16]` SMEM bank-conflict lookups with 2-op ALU `swar_spread_ps4_alu`; added branchless SWAR escape packing (`swar_pack_em8_u32`), `esc_stride == 0` zero-escape fast paths, 4× fewer `ps_fast_tbl` zero-mask loads, and deterministic row-grouped FP32 `k_krt_outlier_fixup`.
- **Universal Multi-Protocol Agent & Eval Harness Gateway (`krt/gateway/`) + Zero-VRAM `PagedPrefixPool` (`krt/krt_prefix_pool.py`)**: Simultaneous single-port serving of OpenAI Chat Completions (`/v1/chat/completions`), OpenAI Responses (`/v1/responses`), Anthropic Messages (`/v1/messages`, `/v1/messages/count_tokens`), and Legacy Completions (`/v1/completions` + `logprobs`), with true token-by-token live SSE streaming (`muse_atem`, `hermes_qwen`, `generic_chat`), CORS/auth/`gzip`/chunked transport, `--print-client-config <harness>`, and 16-token block-aligned radix/LRU prefix pooling (0 extra VRAM, 0 CUDA Graph recaptures).
- **Bundled `5.00 bpw` & `6.00 bpw` Lookup Tables (`tables/pclq_n16k_{5p00b,6p00b}.bin`) + Full `b_raw = 0/1/3` Decode & Dual-Plane INT8 TC Prefill**: Expanded bundled `DP160001` tables from 5 to 7 bitrates (`1.50 / 2.00 / 3.00 / 4.00 / 5.00 / 6.00 / 8.00 bpw`), wired `b_raw == 1` (`6.00 bpw`) and `b_raw == 3` (`8.00 bpw`) across Stream-K `M=1` decode and exact dual-plane INT8 Tensor-Core prefill/speculative verify (`k_krt_unpack_braw_hilo_nk` + `k_krt_igemm_v4_hilo_128x64_k64`, zero BF16 weight truncation, zero extra VRAM), and added dynamic outlier/buffer growth plus rate-aware `auto` mode selection for `5.00 bpw` checkpoints.
- **Formal Verification, Benchmarks & Test Suites**: Expanded `formal/PclqRtInvariants.lean` to **30 axiom-clean Lean 4 theorems** (Theorems 19–30 covering `MODE_E_ZP4`, `-15` SWAR, async ping-pong disjointness, analytical `M=2..16` Stream-K bounds, `K_STAGE=64` XOR swizzle, in-place tree KV compaction, `e2m1` MXFP4 bounds, `PagedPrefixPool` disjointness, `NP4P1` SWAR escape packing, and `MODE_F_FITQ2` algebra/SWAR), added the iso-condition `v1–v5` single-GPU 30B throughput progression figure (`docs/figures/fig5_v1_to_v5_speed_progression.{svg,png}`, `docs/figures/v1_to_v5_bench_5070ti.json`), plus `tests/test_krt_v5_cpu.py`, `tests/test_krt_v5_gateway_cpu.py`, `tests/test_krt_v5_gpu.py`, `tests/test_krt_v5_fitq2_gpu.py`, `docs/architecture_v5.md`, and `docs/architecture_v5_harness_gateway.md`.
- **Measured 30B Single-GPU Performance (RTX 5070 Ti `sm_120`, 16 GB, `Muse-Glimmer-1.5-30B-PCLQ`, 52L, FP8 KV, Q4 LM-Head)**:
  - **`4.00 bpw` (0-Stack `NP4P1`)**: Pure `M=1` Decode **`27.11 tok/s`** (`@128`, `17.3×` vs `v1`, `1.68×` vs `v4`) and **`24.70 tok/s`** (`@12K`); 192-tok Exact Code Refactor **`112.77 tok/s`** (`72×` vs `v1`); Prefill `M=1,024` **`2,256 tok/s`** and `M=12,288` **`1,969.3 tok/s`** (`74×` vs `v1`).
  - **`2.00 bpw` (Zero-Polar `ZP4`)**: Pure `M=1` Decode **`46.14 tok/s`** (`@128`, `29.4×` vs `v1`) and **`39.62 tok/s`** (`@12K`); 192-tok Exact Code Refactor **`182.82 tok/s`** (`116×` vs `v1`); Prefill `M=1,024` **`2,299 tok/s`** and `M=12,288` **`2,044.9 tok/s`** (`77×` vs `v1`).

### Fixed
- **Merged all `v4.0.1` Fixes & Extended to `M = 2..16` Tree Speculative Verification**:
  - Extended speculative CUDA-Graph KV rebind invalidation (`_kv_bind_gen`, `_bound_kv_sig` pointer verification, and `generate_greedy()` `finally` cleanup) and unified 33-int pinned host ring buffers (`_spec_meta_ring`, `_spec_emb_host`, `_spec_acc_ring`) across both `verify_spec_tree_graph()` and `verify_spec_chain_graph()`, preventing stale KV pool replay and tree/chain mask cross-contamination.
  - Included `k_krt_gqa_paged_tree_split` `__half` SMEM KV dequantization parity, 16 GB Windows WDDM VRAM spillover guard (`--max-seq 0` auto-sizing + `PagedKvCache.estimate_vram_bytes()`), `prefill_chunk()` OOB guard, drafter reset on `lcp == 0` / `/v1/reset_cache` / `generate_greedy()`, and cross-SM GPU test tolerances.

## [4.0.1] - 2027-01-01

### Fixed
- **Speculative CUDA-Graph Stale KV Cache & Determinism (`krt/pclq_runtime.py`, `csrc/krt_paged_kv_attn.cuh`, `krt/serve_pclq_openai.py`)**:
  - Invalidated `KumikoRuntime._spec_graphs` (and bumped `_kv_bind_gen`) on every `bind_kv_cache()` / `bind_halo_desk()` call and on `generate_greedy()` exit, and verified the bound KV pool pointer signature before replaying captured `krt_engine_spec_step` graphs. Prevents replaying graphs with stale KV pool addresses when PyTorch's caching allocator reuses `block_table` / `spec_logits` across consecutive runs or prompts.
  - Replaced per-step pageable CPU tensor allocations in `verify_spec_chain_graph()` with race-free pinned host ring buffers (`_spec_meta_ring`, `_spec_emb_host`) and an invariant static `_spec_mask_gpu`; reset `NgramPromptDrafter` on new `generate_greedy()` calls, `/v1/reset_cache`, and `lcp == 0` requests.
  - Matched `k_krt_gqa_paged_tree_split` active draft token KV dequantization to `k_krt_gqa_paged_flash_decode_split`'s `__half` SMEM rounding, eliminating FP8/INT8 Token-0 drift between speculative verify and `M=1` decode.
- **16 GB Windows WDDM VRAM Spillover Guard (`krt/krt_kv_cache.py`, `krt/pclq_runtime.py`, `scripts/bench_krt_v2.py`, `krt/serve_pclq_openai.py`)**:
  - Added exact `PagedKvCache.estimate_vram_bytes()` / `max_seq_for_vram_budget()` and `KumikoRuntime.recommended_max_seq()` with OS-aware WDDM headroom checks.
  - Changed CLI default `--max-seq` to `0` (auto-sizing up to `32768` within safe free VRAM headroom) and added explicit spillover warnings when a user-specified `--max-seq` exceeds safe GPU headroom.
- **Cross-SM GPU Test Assertions (`tests/test_krt_v2_gpu.py`, `tests/test_krt_v4_gpu.py`)**:
  - Aligned `test_krt_v4_gpu.py` random LM-head near-tie verification with `test_krt_v2_gpu.py` (`top1_match or top1_gap < 0.05`) and added a multi-run KV-rebind speculative CUDA-Graph determinism regression test (`[3/3 SPEC_GRAPH REBIND & DETERMINISM]`).
  - Aligned `test_krt_v2_gpu.py` `[5/8 MULTI-4 STREAM-K]` BF16 split-reduction tolerance (`5e-4`, matching 4W-vs-1W) and quantized KV prefill-vs-decode tolerance (`1e-2` for `fp8`/`int8`/`q4`) across 36-SM and 76-SM GPUs.

## [4.0.0] - 2027-01-01

### Added
- **Zero-Loss `MODE_D_NP4P1` (`rt_mode = 4`, default) & `MODE_C_BP3E4` (`rt_mode = 3`)**: OpenMP in-memory repacking (`pclq_rt_repack_g2_to_np4p1_cpu` / `pclq_rt_repack_g2_to_bp3e4_cpu`) absorbs the `neg` Polar plane and eliminates Huffman serial bitstream dependencies and LUT warp divergence with `0.000000` archive parity (`--weight-mode auto|np4p1|bp3e4|g2`).
- **Precomputed 16 KB `ps_fast_tbl` (`build_fast_ps_polar_table`, `krt_engine_set_ps_fast_table`)**: Skips 74.4% zero-mask Polar words and replaces dynamic PDEP with a branchless 15-op shift-only table in `decode_polar_ps_only_warp_ldg<FAST_PS>`.
- **CUDA-Graph `M = 2..8` Speculative Verification (`krt_engine_spec_step`)**: Fused `k_krt_streamk_np4p1_mbatch` (`MB ∈ {4, 8}`) + `k_krt_gqa_tree_split_combine` + GPU argmax (`32 B` H2D) paired with an **$O(1)$ incremental suffix `NgramPromptDrafter`** (`max_n=6`, `max_search_window=65536`, `< 0.02 ms/step`, `--speculative auto|ngram|none`, `--spec-max-draft 7`).
- **Bundled PCLQ Lookup Tables (`tables/pclq_n16k_*.bin`) & `model_dir` Fallback**: Ships all 5 `DP160001` tables (`1.50`, `2.00`, `3.00`, `4.00`, `8.00` bpw; `2.35 MiB` total) via `.gitignore` exception `!tables/pclq_n16k_*.bin`, with `resolve_table_path()` falling back to `model_dir` and `model_dir/tables`.
- **OpenAI Server Telemetry & Controls (`krt/serve_pclq_openai.py`)**: Added `--reasoning-effort`, `--audit-jsonl`, `POST /v1/reset_cache`, `speed_stats` in `/v1/health`, `stop` sequence handling, and `prompt_tokens_details.cached_tokens`.
- **Formal Verification & Tests**: Expanded `formal/PclqRtInvariants.lean` to **18 axiom-clean Lean 4.36.0 theorems** (adding Theorems 16–18 for `MODE_D_NP4P1` sign absorption, carry-free `-31` SWAR bias, and speculative chain bounds), plus `tests/test_krt_v4_cpu.py`, `tests/test_krt_v4_gpu.py`, and `docs/architecture_v4.md`.
- OSS governance, issue forms, citation metadata, and CI workflow (`.github/workflows/ci.yml` now verifying v2/v3/v4 CPU suites and bundled lookup tables).

### Changed
- **Prefill & Long-Context Kernels**: Upgraded `k_krt_igemm_v2_128x128` to a 4-stage `cp.async.cg` + 1-bit XOR-swizzled `ldmatrix.x4/x2` pipeline; raised unpack `Carveout` to `100` (4–6× higher occupancy); bypassed single-warp `R3 (M64)` tails; bumped default `prefill_chunk` to `1024`; scaled `kv_n_splits` to `32` on `>= 60` SM GPUs; and upgraded legacy `MODE_A_G2` to a 13-bit SMEM LUT with `USE_FW2` template separation and branchless 5-stage PDEP `expand_info_word`.
- **Persisting L2 Policy (`csrc/krt_arch_hal.cuh`)**: Capped persisting L2 set-aside at `50%` of `max_persisting_l2` with `missProp = cudaAccessPropertyNormal` so active weight streams and unpacked INT8 tiles are never evicted as streaming accesses.
- **Measured 30B Performance (RTX 5070 Ti, `Muse-Glimmer-1.5-30B-PCLQ` 4.00 bpw, FP8 KV, Q4 LM-Head, `14.19 GB` alloc)**: Pure `M=1` Decode `5.06 → 16.11 tok/s` (`@128`, `3.18×`) and `4.74 → 15.17 tok/s` (`@12K`, `3.20×`); Speculative Code-Edit Decode **`61.40 tok/s`** (`100%` exact greedy parity over 192 tokens); Prefill `M=1024` **`1,898 tok/s`** and `M=20` tail `~2,700 → 178.4 ms` (`~15.1×`).

## [3.0.0] - 2026-12-31

### Added
- **MIT + NO CLAUDE License (`MITNC-1.0`)**: Added verbatim `LICENSE`, `NOTICE`, and `SPDX-License-Identifier: LicenseRef-MITNC-1.0` metadata in `pyproject.toml` and `rust/Cargo.toml`.
- **Optional Noesis-Halo v2 / v3 Integration**: Automatic bundle detection (`--memory-mode auto`) preserving standalone Full $O(T)$ Paged KV as default while enabling Strict Total-$O(1)$ Tier-0 Working Desk + `+\log(m_r)` multiplicity-corrected attention on Halo bundles or explicit `--memory-mode noesis_halo[_v2|_v3]`.
- **Unified Spatial Index Engine (`csrc/krt_spatial_index.cuh`)**: Portable CUDA 2-Stage 128D IVF + 4x3D Filtered ANN / Prefix / Macro-Block / VLA index with optional dynamic OptiX 8/9 RT-Core plugin ABI (`csrc/krt_rt_plugin_abi.h`, `csrc/optix_plugin/`).
- **Hybrid SWA + Global & Sparse MoE / Looped Primitives**: Collision-free SWA circular ring (`C >= W + M`), FP32 MoE Top-K router & weighted combine (`csrc/krt_moe.cuh`), and multi-pass looped layer execution.
- **Formal Verification**: Expanded `formal/PclqRtInvariants.lean` to **15 axiom-clean Lean 4.36.0 theorems** (0 warnings, 0 `sorry`, standard axioms only).
- **Zero-Spill 5-Arch Fatbin**: Default build targeting `sm_80, sm_86, sm_89, sm_90a, sm_120 + compute_80` PTX with 0 register spills across all kernel instances.

## [2.0.0] - 2026-12-29

### Added
- Cross-GPU hardware abstraction (`csrc/krt_arch_hal.cuh`, `krt/krt_device.py`) with 3-tier VRAM policy, Persisting L2 pinning, and cached 20-ms per-GPU LUT micro-autotuner.
- Pure C++/CUDA full-model layer engine (`csrc/krt_layer_engine.cuh`) with CUDA Graph M=1 decode and Option 1 Full $O(T)$ Paged KV (`BF16`, `FP8 E4M3`, `INT8`, `Q4_0` group-32) + optional sparse page pruning.
- Persistent Stream-K decode (`R1`) with 4 LUT backends and 0-bitstream-change Multi-Symbol 2-Pair 10-bit LUT, plus `R2` (`M=2..16`) speculative TC verification, `R3` (`M=17..64`) fused MMA, and `R4` (`M>64`) 128x128 IGEMM.
- Zero-borrow `Q4_0` group-64 DP4A LM-Head and zero-VRAM N-gram / Prompt-Lookup speculative drafter (`krt/krt_speculative.py`).
- OpenAI-compatible HTTP server (`krt-serve` / `krt/serve_pclq_openai.py`), vector architecture diagrams (`docs/figures/`), brand assets (`docs/assets/logo/`), and 10 Lean 4 proofs.

## [1.0.0] - 2026-12-28

### Added
- Initial single-GPU Blackwell (`sm_120`) on-the-fly inference runtime for Polar-Coded Lattice Quantization (`PCLQ`, $N = 16{,}384$) with `0.000000 dB` archive parity.
- Multi-threaded C++17/OpenMP PCLQ-RT v1 transcoder (`csrc/pclq_rt_transcode_cpu.cpp`) and AVX-512 VNNI Rust CPU companion benchmark (`rust/src/bin/pclq_cpu_gemv.rs`).
