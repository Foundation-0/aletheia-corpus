# Kumiko Runtime (`krt`) v5 — Architecture Specification
## Zero-Polar `MODE_E_ZP4` · Pure-Bit `MODE_F_FITQ2` · Zero-Stack `MODE_D_NP4P1` · Fused TC `M=2..16` Tree Speculative · `K_STAGE=64` Async & Zero-Unpack Prefill · Universal Gateway & `PagedPrefixPool` · `sm_120a` MXFP4

- **Version**: `5.0.0` (Standard OSI MIT License; 100% backward-compatible with v1–v4 C API, `PCLQ-RT` archives, Option 1 Full $O(T)$ Paged KV, and optional Noesis-Halo v2/v3 Strict Total-$O(1)$ memory)
- **Core Design Principle**: Remove the remaining hardware micro-architectural ceilings left in v4 — local-memory stack traffic in `NP4P1`, dual-plane Polar/Huffman overhead on low-bit `1.50/2.00 bpw` models, scalar `dp4a` saturation in `M=2..16` speculative decode, prefill unpack serialization and barrier overhead, and single-protocol server limitations — while preserving **`0.000000` pure-bit exact integer parity**, **0 stack / 0 spill** across all `ZP4` / `NP4P1` / TC / Prefill `sm_120a` kernels, **7 bundled `DP160001` tables** (`1.50–8.00 bpw`), and **30 axiom-clean Lean 4 formal theorems**. (Approximate / long-context extrapolation attention extensions are intentionally out of scope for v5 so every v5 execution path remains 100% pure-bit exact.)

---

## 1. Zero-Polar `MODE_E_ZP4` (`rt_mode = 5`) for `1.50 / 2.00 bpw`

Real `2.00 bpw` PCLQ weights (`Muse-Glimmer-1.5-30B-PCLQ-2p0b-L16`) have `99.95%–99.995%` of all odd integer weights inside $[-15, +15]$ (`16` odd levels). `MODE_E_ZP4` exploits the exact odd-lattice identity (Lean 4 Theorem 19):

$$w = (2u - 15) + \Delta w_{\text{outlier}}, \qquad u = \operatorname{clip}\!\left(\frac{w + 15}{2},\, 0,\, 15\right) \in \{0,\dots,15\},$$

with the remaining `~0.005%` tail weights merged and strictly sorted by `(n, k)` into the deterministic row-grouped FP32 outlier array (`k_krt_outlier_fixup`).

- **Zero Polar, Zero LUT, Zero Escapes**: Fixed `8,208 B/tile` (`16 B` header + `8,192 B` coalesced `uint4[16][32]` 4-bit nibbles), eliminating BOTH Polar planes (`ps` & `neg`), Huffman tables, and inner-loop escapes completely.
- **Carry-Free `-15` SWAR (Lean 4 Theorem 20)**: Unpacks 4 signed INT8 odd weights per `uint32` via `((lo + 0x71717171u) ^ 0x80808080u)` with mathematically proven zero inter-byte carry.
- **Kernels**: `k_krt_streamk_zp4_m1` (`63` regs, `32 warps/SM`, `0 B` stack / `0 B` spill), `k_krt_streamk_zp4_tc_mbatch` (`M=2..16` fused Tensor Core `mma.m16n8k32.s8`), and `k_krt_unpack_zp4_nk` (`48` regs, `Carveout = 100`).

---

## 2. Zero-Stack `MODE_D_NP4P1` (`rt_mode = 4`)

Auditing `ptxas -v` on v4 revealed that `#pragma unroll 1` over local arrays (`ps_w[16]`, `qv[4]`, `sc_m[MB]`) silently forced `112 B / 144 B / 80 B` of local-memory stack traffic and `4 B` register spills inside the `NP4P1` hot loop. v5 eliminates every byte of local-memory traffic:

- Stages `ps`, `acc`, `sc_m`, `bias_m` in SMEM and holds `uint4` nibbles in scalar `q.x/y/z/w` registers (`0 B` stack, `0 B` spill).
- Replaces `s_ps4[16]` SMEM bank-conflict lookups with 2-op ALU `swar_spread_ps4_alu`, adds an `esc_stride == 0` zero-escape fast path, and cuts `ps_fast_tbl` zero-mask loads by `4×`.
- Upgrades `k_krt_outlier_fixup` from atomic/scattered writes to race-free deterministic row-grouped FP32 accumulation.

---

## 3. Fused Tensor Core `M=2..16` Speculative Verify & Multi-Branch Tree Drafting

- **Unified 4-Warp Tensor Core Stream-K (`k_krt_streamk_{np4p1,zp4}_tc_mbatch`)**: Replaces scalar `dp4a` loops for `M = 2..16` with on-the-fly `mma.m16n8k32.s8` (`0` global unpack, `0` barriers, `0` stack/spill) and analytical `sk_partials` bounds clamping (Lean 4 Theorem 22) verified across `70..256` SMs.
- **Single-Pass `BM = 16` LM-Head**: Extends `k_krt_q4_lmhead_softcap` and `k_krt_int8_lmhead_softcap` to `BM = 16`, verifying up to 16 draft nodes in one LM-Head pass.
- **Zero-VRAM `MultiBranchTreeDrafter` & In-Place KV Compaction**: Tracks up to `max_branches = 3` suffix continuations into a deduplicated topological prefix tree (`M <= 16` nodes, wired into both `KumikoRuntime` and `krt-serve --speculative auto|tree`). When an alternate non-contiguous branch wins, `krt_engine_compact_kv_slots` compacts accepted KV slots in-place with zero write-after-read collisions (Lean 4 Theorem 24).

---

## 4. `K_STAGE = 64` 2-CTA/SM Prefill IGEMM, `KrtPrefillAsyncPipe` & `sm_120a` MXFP4

- **`k_krt_igemm_v4_128x64_k64`**: Doubles K-stage depth from 32 to 64 with 2-bit XOR-swizzled 3-stage `cp.async.cg` (Lean 4 Theorem 23: bijective zero bank conflicts), executing `16 mma` instructions per barrier in `36 KB` SMEM (`2 CTAs/SM`, `126–128` regs, `0` spill).
- **Race-Free Ping-Pong Async Overlap (`KrtPrefillAsyncPipe`)**: Overlaps `k_krt_unpack_*` on a non-blocking `unpack_stream` against `k_krt_igemm_v4_128x64_k64` on the compute stream using persistent `pf_slot_has_event[2]` cross-chunk event tracking (Lean 4 Theorem 21), plus fused layer-tail residual+prep across all 51 inter-layer boundaries.
- **Blackwell `sm_120a` Native MXFP4 (`e2m1`) GEMM Primitive**: Architecture-guarded (`__CUDA_ARCH_FEAT_SM120_ALL`) `mma.sync.aligned.kind::mxf4.block_scale.scale_vec::2X.m16n8k64.row.col.f32.e2m1.e2m1.f32.ue8m0` kernel (`k_krt_gemm_mxfp4_128x64_sm120a`, `110–124` regs, `24 KB` SMEM, `2 CTAs/SM`) + `k_krt_quant_bf16_to_mxfp4_e2m1` + bit-exact CPU codec (Lean 4 Theorem 25).

---

## 5. Pure-Bit Zero-Unpack ZP4 Prefill & `MODE_F_FITQ2` (`rt_mode = 6`, `csrc/krt_fitq2_igemm_v5.cuh`)

- **Zero-Unpack Fused ZP4 Prefill (`k_krt_igemm_v5_fused_zp4_128x64_k64`)**: Eliminates the intermediate `d_w_unpack` global DRAM write/read round-trip during `MODE_E_ZP4` prefill with `0.0` `max_diff` parity against unpack+IGEMM (`32 KB` SMEM, `2 CTAs/SM`, `0` spill).
- **Pure-Bit `MODE_F_FITQ2` (`rt_mode = 6`, `2.008 bpw` Direct-INT8 SoA `16×16` Tiles)**: Stores pure 2-bit odd-lattice weights (`{-3, -1, +1, +3}` via zero-carry 2-op SWAR `((2u + 0x7D) ^ 0x80)`, Lean 4 Theorem 30) with factored-centre on-the-fly dot-product accounting (Theorem 28) and bijective `8×8` `16×16` macro-tile partitioning (Theorem 29):
  - `k_krt_streamk_fitq2_m1` (`64×128` half-tile granularity, optional fused `H16` epilogue, `0` spill)
  - `k_krt_streamk_fitq2_tc_mbatch` (zero-stack `M=2..16` fused INT8 TC speculative verify)
  - `k_krt_igemm_v5_fused_fitq2_rowsc_multi_128x128_k64` & `k_krt_igemm_v5_fused_fitq2_128x64_k64` (zero-unpack pure-INT32 multi-projection Prefill IGEMM).

---

## 6. Universal Multi-Protocol Agent & Eval Harness Gateway + Zero-VRAM `PagedPrefixPool`

Full wire-protocol, incremental-parser, and prefix-pool details live in [`docs/architecture_v5_harness_gateway.md`](architecture_v5_harness_gateway.md):

- **Simultaneous Single-Port Serving (`krt/gateway/`)**: OpenAI Chat Completions (`/v1/chat/completions`), OpenAI Responses (`/v1/responses` + `previous_response_id`), Anthropic Messages (`/v1/messages` + `/v1/messages/count_tokens`), Legacy Completions (`/v1/completions` + `logprobs`), CORS/auth/`gzip`/chunked transport, and `--print-client-config <harness>`.
- **Live Token-by-Token Streaming & Pluggable Dialects**: `IncrementalMuseParser` (`muse_atem`), `HermesQwenDialect` (`hermes_qwen`), and `GenericChatDialect` (`generic_chat`).
- **Zero-VRAM `PagedPrefixPool` (`krt/krt_prefix_pool.py`)**: 16-token block-aligned radix/LRU prefix pool over existing `PagedKvCache.block_table` (0 extra VRAM, 0 new CUDA kernels, 0 CUDA Graph recaptures, ephemeral side-request isolation, Lean 4 Theorem 26).

---

## 7. Axiom-Clean Formal Verification (`formal/PclqRtInvariants.lean`, Theorems 1–30)

v5 expands the verified suite from 18 to **30 theorems** (0 warnings, 0 `sorry`/`admit`/`native_decide`, standard Lean kernel axioms only):

| # | Theorem | Proven Guarantee |
| :-: | :--- | :--- |
| 19 | `zp4_odd_lattice_split_exact` | Exact odd-lattice decomposition `w = (2u - 15) + dw_outlier` with `dw = 0` on `[-15, +15]` |
| 20 | `zp4_swar_bias15_no_carry` | Carry-free `-15` SWAR `((2u + 113) ^ 128) = 2u - 15` across all 16 nibble values |
| 21 | `prefill_async_pingpong_disjoint` | Strict ping-pong slot disjointness `cur_slot ≠ next_slot` across all prefill steps |
| 22 | `streamk_mbatch_partials_in_bounds` | Analytical `sk_partials` buffer safety for `M=2..16` across arbitrary SM counts |
| 23 | `igemm_v4_k64_xor_swizzle_bijection` | Bijective 2-bit XOR SMEM bank swizzle for `K_STAGE = 64` (0 bank conflicts) |
| 24 | `tree_kv_compact_in_place_safe` | Collision-free ascending in-place KV slot compaction (`src[k] >= k`, `src[k] < src[k']`) |
| 25 | `mxfp4_e2m1_sign_mag_bound` | Exact 16-level `e2m1` sign-magnitude representation bounds (`|val| <= 6.0`) and monotonicity |
| 26 | `paged_prefix_pool_disjoint_writable_pages` | Zero-VRAM `PagedPrefixPool` writable-page disjointness & lossless ephemeral release |
| 27 | `np4p1_swar_em8_pack_exact` | Exhaustive 256-case `swar_pack_em8_u32` escape packing & branchless `dk` exactness |
| 28 | `fitq2_factored_centre_exact` | `MODE_F_FITQ2` factored-centre dot identity eliminating global `wsum_a` |
| 29 | `fitq2_tile_partition_exact` | Bijective `128×128` → `8×8` `16×16` tile partition & mixed-mode dispatch exact cover |
| 30 | `fitq2_swar_odd_i8_exact` | Zero-carry 2-op SWAR `((2u + 0x7D) ^ 0x80) = 2u - 3` across all 2-bit codes |
