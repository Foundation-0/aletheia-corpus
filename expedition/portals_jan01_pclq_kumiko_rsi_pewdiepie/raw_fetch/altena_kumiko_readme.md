<div align="center">
  <br>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/logo/logo-horizontal/kumiko-horizontal-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/logo/logo-horizontal/kumiko-horizontal-light.svg">
    <img alt="KUMIKO — Kumiko Runtime (krt) v5" src="docs/assets/logo/logo-horizontal/kumiko-horizontal-light.svg" width="440">
  </picture>
  <br><br>
  <strong>Cross-GPU, Hardware-Adaptive Single-GPU Inference Runtime for Polar-Coded Lattice Quantization (<code>N = 16,384</code>)</strong>
  <br>
  <sub>Ampere (<code>sm_80</code> / <code>sm_86</code>) &middot; Ada (<code>sm_89</code>) &middot; Hopper (<code>sm_90a</code>) &middot; Blackwell (<code>sm_100a</code> / <code>sm_120a</code>) &middot; AVX-512 VNNI Companion</sub>
  <br><br>
  <a href="https://github.com/Altena-Works/kumiko-runtime/actions/workflows/ci.yml"><img alt="CI" src="https://github.com/Altena-Works/kumiko-runtime/actions/workflows/ci.yml/badge.svg"></a>
  <a href="LICENSE"><img alt="License: MIT" src="https://img.shields.io/badge/License-MIT-2B8A6E.svg"></a>
  <a href="formal/PclqRtInvariants.lean"><img alt="Lean 4.36.0: 30 Theorems" src="https://img.shields.io/badge/Lean%204.36.0-30%20Theorems-2B8A6E.svg"></a>
  <a href="https://github.com/Altena-Works/research/tree/main/pclq"><img alt="Preprint: PCLQ v1.0" src="https://img.shields.io/badge/Preprint-PCLQ%20v1.0-3B73B9.svg"></a>
  <a href="https://huggingface.co/4ltena/Muse-Glimmer-1.5-30B-PCLQ"><img alt="Hugging Face: Muse-Glimmer-1.5-30B-PCLQ" src="https://img.shields.io/badge/Hugging%20Face-30B--PCLQ-E8A900.svg"></a>
  <br><br>
  <a href="#whats-new-in-v5">What's New in v5</a> &nbsp;&middot;&nbsp;
  <a href="#benchmarks">Benchmarks (v1–v5)</a> &nbsp;&middot;&nbsp;
  <a href="#overall-architecture">Architecture</a> &nbsp;&middot;&nbsp;
  <a href="#execution-regimes">Execution Regimes</a> &nbsp;&middot;&nbsp;
  <a href="#core-theory--algorithms">Core Theory</a> &nbsp;&middot;&nbsp;
  <a href="#formal-verification">Lean 4 Proofs</a> &nbsp;&middot;&nbsp;
  <a href="#quick-start">Quick Start</a> &nbsp;&middot;&nbsp;
  <a href="#repository-layout">Layout</a> &nbsp;&middot;&nbsp;
  <a href="#paper--citation">Paper</a> &nbsp;&middot;&nbsp;
  <a href="#license">License</a>
  <br><br>
</div>

---

**Kumiko Runtime (`krt`) v5** executes **Polar-Coded Lattice Quantization (PCLQ, $N = 16{,}384$)** checkpoints on a single GPU with **0.000000 dB archive parity**, zero PyTorch eager layer overhead, and **7 bundled lookup tables** (`tables/pclq_n16k_*.bin` covering `1.50 / 2.00 / 3.00 / 4.00 / 5.00 / 6.00 / 8.00 bpw`, zero external table downloads). Building on v4's `MODE_D_NP4P1` and CUDA-Graph speculative engine, **v5 introduces Zero-Polar `MODE_E_ZP4` & Zero-Unpack Fused ZP4 Prefill for `1.50/2.00 bpw`, Pure-Bit `MODE_F_FITQ2` (`rt_mode = 6`, `2.008 bpw` Direct-INT8 SoA `16×16` engine), zero-stack & deferred-lockstep `MODE_D_NP4P1`, unified Tensor Core `M = 2..16` Multi-Branch Tree speculative verification with in-place KV compaction, `K_STAGE = 64` 2-CTA/SM async-overlapped prefill IGEMM, a universal single-port multi-protocol agent/eval gateway (`krt/gateway/`) + zero-VRAM `PagedPrefixPool`, and Blackwell `sm_120a` native MXFP4 (`e2m1`) GEMM primitives**, backed by **30 axiom-clean Lean 4 formal proofs** under the standard **MIT License**.

| Codec & Parity | Cross-GPU Portability | Long-Context Memory (Selectable) | Formal Guarantees |
| :--- | :--- | :--- | :--- |
| **PCLQ ($N = 16{,}384$)**<br>Zero-loss `ZP4` / `FITQ2` / `NP4P1` / `BP3E4` / `G2`<br>`0.000000 dB` uniform-rate parity (7 bundled rates) | **5-Arch Fatbin + PTX**<br>`sm_80 / 86 / 89 / 90a / 120a`<br>`+ compute_80`, 0-stack v5 kernels | **Default: Full $O(T)$ Paged KV + `PagedPrefixPool`**<br>`BF16 / FP8 / INT8 / Q4_0` (+ optional 3D AABB prune)<br>**Optional: Noesis-Halo v2 / v3** ($O(1)$) | **30 Lean 4 Theorems**<br>0 warnings, 0 `sorry`<br>standard axioms only |

---

## What's New in v5

- **Zero-Polar `MODE_E_ZP4` (`rt_mode = 5`, `--weight-mode auto|zp4`) & Zero-Unpack ZP4 Prefill**: Eliminates BOTH Polar planes, Huffman LUTs, and inner-loop escapes on `1.50 / 2.00 bpw` checkpoints via the exact odd-lattice identity $w = (2u - 15) + \Delta w_{\text{outlier}}$ (`8,208 B/tile`, `99.995%` zero-outlier on `2.00 bpw`, `63` regs, `32 warps/SM`, `0 B` stack / `0 B` spill, Lean 4 Theorems 19–20), plus zero-`d_w_unpack` fused `k_krt_igemm_v5_fused_zp4_128x64_k64` (`csrc/krt_fitq2_igemm_v5.cuh`, `max_diff = 0.0`).
- **Pure-Bit `MODE_F_FITQ2` (`rt_mode = 6`, `2.008 bpw` Direct-INT8 SoA `16×16` Engine)**: Pure-bit exact integer `2.008 bpw` format (`csrc/krt_fitq2_igemm_v5.cuh`, Lean 4 Theorems 28–30) with `64×128` half-tile `M=1` Stream-K, fused `M=2..16` INT8 TC speculative verify, and zero-unpack pure-INT32 `128×128` multi-projection Prefill IGEMM.
- **Zero-Stack & Deferred-Lockstep `MODE_D_NP4P1` (`rt_mode = 4`)**: Eliminates all `112–144 B` local-memory stack frames and `4 B` register spills via SMEM staging, 2-op ALU `swar_spread_ps4_alu`, branchless SWAR escape packing (`swar_pack_em8_u32`, Lean 4 Theorem 27), `esc_stride == 0` fast paths, and race-free deterministic row-grouped `k_krt_outlier_fixup`.
- **Fused Tensor Core `M = 2..16` Multi-Branch Tree Speculative Verification (`--speculative auto|tree`)**: Unified 4-warp `mma.m16n8k32.s8` Stream-K (`k_krt_streamk_{np4p1,zp4,fitq2}_tc_mbatch`) + single-pass `BM = 16` Q4/INT8 LM-Head + zero-VRAM `MultiBranchTreeDrafter` (up to 16-node branching prefix trees) + collision-free in-place `krt_engine_compact_kv_slots` KV compaction (Lean 4 Theorems 22 & 24).
- **`K_STAGE = 64` 2-CTA/SM Prefill IGEMM (`k_krt_igemm_v4_128x64_k64`) + `KrtPrefillAsyncPipe` + `sm_120a` Native MXFP4**: 3-stage 2-bit XOR-swizzled `cp.async.cg` (Lean 4 Theorem 23), race-free double-buffered unpack↔IGEMM overlap (Lean 4 Theorem 21), fused 51 layer-tail residual+prep launches, and architecture-guarded Blackwell `sm_120a` MXFP4 (`e2m1`) GEMM primitive (Lean 4 Theorem 25).
- **Universal Multi-Protocol Agent & Eval Harness Gateway (`krt/gateway/`) + Zero-VRAM `PagedPrefixPool` (`krt/krt_prefix_pool.py`)**: Simultaneous single-port serving of OpenAI Chat Completions (`/v1/chat/completions`), OpenAI Responses (`/v1/responses`), Anthropic Messages (`/v1/messages`, `/v1/messages/count_tokens`), and Legacy Completions (`/v1/completions` + `logprobs`) with true token-by-token live SSE streaming (`muse_atem`, `hermes_qwen`, `generic_chat`), `--print-client-config <harness>`, and radix/LRU 16-token prefix page sharing (0 extra VRAM, 0 CUDA Graph recaptures, Lean 4 Theorem 26).
- **7 Bundled `DP160001` Lookup Tables**: Adds `5.00 bpw` (`b_raw=0`) and `6.00 bpw` (`b_raw=1`, with full CUDA `b_raw=1/3` runtime dispatch) alongside `1.50 / 2.00 / 3.00 / 4.00 / 8.00 bpw`.

*(See [`docs/architecture_v5.md`](docs/architecture_v5.md) for the full v5 kernel & math specification, and [`docs/architecture_v5_harness_gateway.md`](docs/architecture_v5_harness_gateway.md) for the universal gateway & prefix-pool design.)*

<a id="benchmarks"></a>
### Measured 30B Single-GPU Performance (`krt` v1 → v5, `Muse-Glimmer-1.5-30B-PCLQ`, $L=16$, 52 Layers)

![Kumiko Runtime (krt) v1–v5 Single-GPU 30B Inference Throughput Progression](docs/figures/fig5_v1_to_v5_speed_progression.png)

> **Figure 5 | End-to-end single-GPU 30B inference throughput progression across Kumiko Runtime (`krt`) v1–v5.** Measured on a single **RTX 5070 Ti (`sm_120`, 16 GB VRAM)** running 52-layer `Muse-Glimmer-1.5-30B-PCLQ` ($L = 16$, $V = 202{,}048$). Versions `v1`–`v5` left of the dashed vertical divider are evaluated at identical `4.00 bpw` bitrate (`Muse-Glimmer-1.5-30B-PCLQ-4p0b-L16`); `v5 (2b)` right of the divider evaluates v5's Zero-Polar `MODE_E_ZP4` on `2.00 bpw` (`Muse-Glimmer-1.5-30B-PCLQ-2p0b-L16`). `v2`–`v5` use `FP8` Paged KV (`max_seq = 24,576`) and `Q4_0` LM-Head; `v1` uses its native `BF16` static KV and `INT8` LM-Head. **(a)** Pure `M = 1` CUDA-Graph decode throughput (`tok/s`, 32 timed steps) at `@ctx = 128` (solid bars) vs `@ctx = 12,288` (outlined bars); `v1` spills WDDM shared memory at 12K due to its unchunked dense BF16 mask, whereas `v5` reaches `27.11 tok/s` (`17.3×` vs `v1`) at `4.00 bpw` and `46.14 tok/s` (`29.4×`) at `2.00 bpw`. **(b)** 192-token Code-Refactor exact greedy decode (`100%` bitwise match to `M = 1`): `v1`–`v3` run best in `M = 1` (`1.57` / `5.04` / `5.04 tok/s`), while CUDA-Graph speculative verification in `v4` (`61.40 tok/s`, `39×`) and fused Tensor Core `M = 2..16` verification in `v5` reach `112.77 tok/s` (`72×`, `4.00 bpw`) and `182.82 tok/s` (`116×`, `2.00 bpw`). **(c)** Chunked prefill throughput at `M = 1,024` (solid) and `M = 12,288` (outlined): `v1` spills WDDM at 12K (`26.5 tok/s`), whereas `v5` sustains `2,256 / 1,969 tok/s` (`4.00 bpw`) and `2,299 / 2,045 tok/s` (`2.00 bpw`, `77×` vs `v1` at 12K; `M = 20` tail improves from `3,109 ms` in `v2`/`v3` to `120.1 ms` in `v5`). All multipliers shown above bars are relative to `v1`. *(Vector source: [fig5_v1_to_v5_speed_progression.svg](docs/figures/fig5_v1_to_v5_speed_progression.svg); raw measurements: [v1_to_v5_bench_5070ti.json](docs/figures/v1_to_v5_bench_5070ti.json))*

| Workload | `v1` (`4b`, PyTorch) | `v2` (`4b`, C++ `G2`) | `v3` (`4b`, Full $O(T)$) | `v4` (`4b`, `NP4P1`) | **`v5` (`4b`, 0-Stack `NP4P1`)** | **`v5` (`2b`, `ZP4`)** |
| :--- | :---: | :---: | :---: | :---: | :---: | :---: |
| **Pure `M=1` Decode `@ctx=128`** (CUDA Graph) | `1.57 tok/s`<br>(`636.6 ms`) | `5.07 tok/s`<br>(`197.4 ms`) | `5.06 tok/s`<br>(`197.4 ms`) | `16.11 tok/s`<br>(`62.08 ms`) | **`27.11 tok/s`**<br>(`36.89 ms`, **`17.3×`**) | **`46.14 tok/s`**<br>(`21.67 ms`, **`29.4×`**) |
| **Pure `M=1` Decode `@ctx=12,288`** (CUDA Graph) | WDDM spill | `4.75 tok/s`<br>(`210.6 ms`) | `4.73 tok/s`<br>(`211.2 ms`) | `15.17 tok/s`<br>(`65.90 ms`) | **`24.70 tok/s`**<br>(`40.49 ms`) | **`39.62 tok/s`**<br>(`25.24 ms`) |
| **12K Context KV Attention Overhead** | — | `+13.24 ms/tok` | `+13.80 ms/tok` | `+3.82 ms/tok` | **`+3.60 ms/tok`** | **`+3.57 ms/tok`** |
| **Code Refactor (192 tok, 100% Exact Greedy)** | `1.57 tok/s` (`M=1`) | `5.04 tok/s` (`M=1`) | `5.04 tok/s` (`M=1`) | `61.40 tok/s` (`39×`) | **`112.77 tok/s`** (**`72×`**) | **`182.82 tok/s`** (**`116×`**) |
| **Prefill Tail `M=20`** | `54.7 tok/s`<br>(`365.7 ms`) | `6.43 tok/s`<br>(`3,110 ms`) | `6.43 tok/s`<br>(`3,109 ms`) | `112.1 tok/s`<br>(`178.4 ms`) | **`146.5 tok/s`**<br>(`136.5 ms`) | **`166.5 tok/s`**<br>(`120.1 ms`) |
| **Prefill `M=512` / `1,024` / `2,048`** | `772` / `989` / `1,091` | `841` / `836` / `827` | `840` / `836` / `827` | `1,646` / `1,898` / `1,739` | **`1,846` / `2,256` / `2,190`** | **`2,270` / `2,299` / `2,289`** |
| **Prefill `M=12,288`** | `26.5 tok/s`<br>(WDDM spill) | `793.5 tok/s`<br>(`15.49 s`) | `793.1 tok/s`<br>(`15.49 s`) | `1,321.2 tok/s`<br>(`9.30 s`) | **`1,969.3 tok/s`**<br>(`6.24 s`, **`74×`**) | **`2,044.9 tok/s`**<br>(`6.01 s`, **`77×`**) |

*(See [`docs/architecture_v5.md`](docs/architecture_v5.md) and [`docs/architecture_v4.md`](docs/architecture_v4.md) for the full kernel & math specifications.)*

---

## Overall Architecture

![Kumiko Runtime (krt) v2 Cross-GPU Hardware-Adaptive Architecture](docs/figures/fig1_overall_architecture.png)

> **Figure 1 | Kumiko Runtime (`krt`) v2 end-to-end architecture and cross-GPU hardware mapping.** **(01)** `KrtDeviceProfile` dynamically probes SM count, SMEM, L2 / Persisting L2, Cluster DSMEM, RT-Core availability, and VRAM tier at startup, pinning hot activations and KV in Persisting L2 while streaming 1-use compressed PCLQ tiles via `cp.async.cg.L2::128B` (evict-first). **(02)** SMEM-adaptive 2-pass Hadamard $Q_L$ prep routes batches across four Speed-of-Light compute regimes (`R1`–`R4`). **(03)** The pure C++/CUDA layer engine executes all decoder layers with zero PyTorch eager ops and zero dense masks over Full $O(T)$ Paged KV and an optional `ctx >= 32K` sparse page pruner. **(04)** Output projection uses a zero-borrow `Q4_0` group-64 DP4A LM-Head and deterministic GPU Argmax, backed by 10 Lean 4 proofs, a zero-spill 5-arch fatbin, and an AVX-512 VNNI Rust companion. *(Vector source: [fig1_overall_architecture.svg](docs/figures/fig1_overall_architecture.svg))*

### Cross-GPU Hardware Abstraction & 3-Tier VRAM Policy

At initialization, `krt_probe_device_profile` (`csrc/krt_arch_hal.cuh`) inspects the active GPU and caches a 20-ms first-run LUT micro-autotuner profile per device. Compressed weight reads bypass L1 (`cp.async.cg` + `L2::evict_first`) while hot activations and KV windows reside in Persisting L2, with PDL overlap enabled automatically on `sm_90+`.

| VRAM Tier | Target Capacity | `embed_tokens` Placement | Default Paged KV | Default LM-Head |
| :--- | :--- | :--- | :--- | :--- |
| **Tier 0** | `>= 22 GiB` | GPU-resident | `FP8 E4M3` (`2.0×` smaller) | `Q4_0` or `INT8` |
| **Tier 1** | `14–21 GiB` (e.g., 16 GB consumer GPUs) | Pinned Host RAM (Async DMA) | `FP8 E4M3` / `Q4_0` | `Q4_0` (`0.68 GiB` @ 202K vocab) |
| **Tier 2** | `< 14 GiB` | Pinned Host RAM (Async DMA) | `Q4_0` group-32 (`3.6×` smaller) | `Q4_0` group-64 DP4A |

---

## Execution Regimes

`csrc/krt_kernels.cu` dispatches every matmul and projection onto the optimal Speed-of-Light regime for batch size `M`:

| Regime | Batch `M` | Primary Kernels | Key v5 Capabilities |
| :--- | :---: | :--- | :--- |
| **Input Prep** | Any `M` | `k_krt_prep_i8_blk`, `k_krt_prep_multi_i8_blk`, `k_krt_postnorm_res_add` | SMEM-adaptive 2-pass Hadamard $Q_L$ (`FP32` SMEM → `FP16` SMEM up to `K = 49,152` → L2-tiled fallback); centered (`1+w`) & standard RMSNorm; fused 51-boundary prefill tail residual+prep |
| **R1: Decode** | `M = 1` | `k_krt_streamk_zp4_m1`, `k_krt_streamk_np4p1_m1`, `k_krt_streamk_fitq2_m1`, `k_krt_streamk_bp3e4_m1` | Zero-Polar `MODE_E_ZP4` (`1.5–2b`, `63` regs, `32 warps/SM`, `0` stack/spill) + 0-stack deferred-lockstep `MODE_D_NP4P1` (`4b`, 16 KB `ps_fast_tbl`, branchless `swar_pack_em8_u32`) + pure-bit `MODE_F_FITQ2` + legacy `MODE_C_BP3E4` / `MODE_A_G2` |
| **R2: Speculative** | `M = 2..16` | `k_krt_streamk_{np4p1,zp4,fitq2}_tc_mbatch`, `k_krt_gqa_tree_split_combine`, `k_krt_kv_compact_accepted_slots` | Unified 4-warp Tensor Core `mma.m16n8k32.s8` CUDA-Graph `krt_engine_spec_step` (`0` global unpack, `0` stack/spill) verifying up to 16 branching draft nodes from zero-VRAM `MultiBranchTreeDrafter` with collision-free in-place KV compaction |
| **R3 / R4: Prefill** | `M > 16` | `k_krt_igemm_v4_128x64_k64`, `k_krt_igemm_v5_fused_zp4_128x64_k64`, `k_krt_igemm_v5_fused_fitq2_*` | `K_STAGE = 64` 2-CTA/SM 3-stage 2-bit XOR-swizzled `cp.async.cg` IGEMM (`16 mma`/barrier, `0` spill) overlapped with `k_krt_unpack_*` via race-free `KrtPrefillAsyncPipe`, plus zero-unpack fused ZP4 / pure-INT32 FITQ2 prefill & `sm_120a` native MXFP4 (`e2m1`) |
| **LM-Head & Argmax** | Any `M` | `k_krt_q4_lmhead_softcap`, `k_krt_int8_lmhead_softcap`, `k_krt_argmax_f32` | Single-pass `BM = 16` zero-borrow `Q4_0` group-64 DP4A (`0.68 GiB` vs `1.25 GiB` INT8) + fused `output_multiplier` / `softcap * tanh` + deterministic GPU Argmax |

---

## Core Theory & Algorithms

### 1. PCLQ Rotation, Exact Polar Kronecker Transpose & Carry-Free SWAR

![Core Theory I: PCLQ Rotation, Polar Kronecker Transpose and 7-Op Carry-Free SWAR](docs/figures/fig2_pclq_polar_swar_theory.png)

> **Figure 2 | Mathematical foundations of lossless on-the-fly PCLQ reconstruction (`formal/PclqRtInvariants.lean`, Theorems 1–5).** **(a)** Activations undergo an orthonormal 2-pass strided Hadamard rotation $Q_L = H_{128}\operatorname{diag}(s_2)P_{\text{stride}}H_{128}$; weights reconstruct as $w = (-1)^{\text{neg}}(8q + 2\cdot ps + 1)\Delta_{\text{tile}}$ from canonical-prefix base symbols $q$ and $G_2^{\otimes 14}$ Polar coset bits with `0.000000 dB` archive parity. **(b)** Theorem 1 proves that transposing any $2^a \times 2^b$ tile before 1D row-major Polar transform equals transposing afterward via Fubini commutativity over $\mathrm{GF}(2)$, eliminating runtime SMEM transposes. **(c)** Theorems 2–5 prove that pre-baking $b_0 = 8q+1 \pmod{256}$ leaves bit 1 clear for carry-free `+2·ps` OR and keeps every byte odd so branchless 2's-complement negation `(pk ^ mask) + nl` yields zero inter-lane carry across all 4 packed bytes, while dual-ended lane slices (`p_fwd++` vs `--p_bwd`) stay strictly disjoint for 2-way ILP. *(Vector source: [fig2_pclq_polar_swar_theory.svg](docs/figures/fig2_pclq_polar_swar_theory.svg))*

### 2. Persistent Stream-K Scheduling & 3-Tier Multi-Symbol LUT Hierarchy

![Core Theory II: Persistent Stream-K Scheduling and 3-Tier Multi-Symbol LUT](docs/figures/fig3_streamk_lut_theory.png)

> **Figure 3 | Zero-wave-quantization scheduling and multi-tier LUT acceleration (`csrc/krt_kernels.cu`, Theorems 6–8).** **(a)** Standard grid launches waste SM capacity during partial tail waves; Persistent Stream-K assigns contiguous work-tile intervals $[w_{\text{begin}}(c), w_{\text{end}}(c))$ across $G$ resident 1-warp CTAs with closed-form tile ownership (Theorems 6–7) and Barrett FastDiv (Theorem 8), finishing split-$K$ tiles inside a single kernel via a self-resetting deterministic barrier with zero float `atomicAdd` and zero second reduce kernel. **(b)** A 20-ms per-GPU micro-autotuner chooses among four LUT backends spanning Register L0 (`__shfl_sync`), 4 KB SMEM L1, and TMU read-only cache (`__ldg`) dual-porting (`bsA` on SMEM, `bsB` on TMU). **(c)** The 0-bitstream-change Multi-Symbol 2-Pair 10-bit LUT emits four packed INT8 weights per lookup whenever $\ell_1 + \ell_2 \le 10$, verified bit-exact across all 8 `(4 LUT backends × Multi-Symbol {0, 1})` combinations. *(Vector source: [fig3_streamk_lut_theory.svg](docs/figures/fig3_streamk_lut_theory.svg))*

### 3. Option 1 Full $O(T)$ Paged KV, 3D-AABB Pruning & Zero-Borrow `Q4_0` LM-Head

![Core Theory III: Option 1 Full O(T) Paged KV, 3D AABB Pruning and Zero-Borrow Q4_0 LM-Head](docs/figures/fig4_paged_kv_spec_q4_theory.png)

> **Figure 4 | Long-context KV memory hierarchy, sparse page pruning, and quantized output/speculative decoding (`csrc/krt_paged_kv_attn.cuh`, `csrc/krt_rt_kv_pruner.cuh`, Theorems 9–10).** **(a)** Option 1 preserves the full $O(T)$ KV history in 16-token physical pages via `block_table` with register-enforced sliding-window bounds (Theorem 9, zero dense attention mask), supporting `BF16`, `FP8 E4M3`/`INT8` (`2.0×` smaller), and `Q4_0` group-32 (`3.6×` smaller) with 16:1 GQA collaborative SMEM page reuse and Split-KV Flash Decode. **(b)** At `ctx >= 32K`, each closed page tracks an FP16 Key centroid and 3D Hadamard-sign AABB; a unified pruner ABI (portable CUDA default + optional OptiX RT-Core BVH hook with automatic fallback) selects pinned Sink + Recent + Top-$K$ active pages without evicting KV from VRAM. **(c)** Theorem 10 proves the zero-borrow offset-nibble identity $\sum q_i x_i = \sum (q_i+8)x_i - 8\sum x_i$ with $u_i \in [1, 15]$, enabling unsigned `dp4a.u32.s32` LM-Head projection (`0.68 GiB` vs `1.25 GiB` INT8 at 202K vocab), paired with zero-VRAM N-gram speculative tree verification (`R2 M = 2..16`). *(Vector source: [fig4_paged_kv_spec_q4_theory.svg](docs/figures/fig4_paged_kv_spec_q4_theory.svg))*

---

## Formal Verification

All 30 invariants in [formal/PclqRtInvariants.lean](formal/PclqRtInvariants.lean) compile with **0 warnings**, **0 `sorry` / `admit` / `native_decide`**, and standard Lean 4 kernel axioms only (`propext`, `Classical.choice`, `Quot.sound`):

| # | Theorem | Proven Guarantee |
| :-: | :--- | :--- |
| 1 | `polar_kronecker_transpose` | Transpose-before-Polar equals Polar-then-transpose over $\mathrm{GF}(2)$ for all $2^a \times 2^b$ tiles |
| 2–3 | `swar_spread_ps4_exact`, `swar_spread_neg4_exact` | Exact 4-bit to 4-byte lane broadcast masks for Polar coset (`ps`) and sign (`neg`) bits |
| 4 | `swar_odd_byte_add2ps_neg_no_carry` | Bitwise `+2·ps` OR and branchless 2's-complement negation produce zero inter-lane carry |
| 5 | `dual_ended_word_slice_disjoint` | Forward (`p_fwd++`) and backward (`--p_bwd`) 32-bit lane streams never collide |
| 6–7 | `streamk_partition_exact_cover`, `streamk_tile_owner_exact` | Contiguous Stream-K work intervals partition `[0, W)` with closed-form tile owner `c < G` |
| 8 | `barrett_fastdiv_exact` | Barrett reciprocal multiplication `(u * magic) / 2^E = u / d` exactness |
| 9 | `paged_kv_swa_window_bounds` | Register-enforced Paged KV sliding-window start/end bounds and monotonic page ordering |
| 10 | `q4_offset_dot_identity` | Zero-borrow `Q4_0` offset-nibble identity `(q + 8) * x - 8 * x = q * x` for `q ∈ [-7, 7]` |
| 11–13 | `halo_working_desk_o1_bound`, `halo_ring_write_slot_exact`, `halo_multiplicity_conservation` | Strict $O(1)$ Working Desk disjointness, circular ring write bounds, and exact `+\log(m_r)` conservation |
| 14 | `spatial_index_double_buffer_race_free` | Race-free async double-buffer active/write slot disjointness (`active ≠ write`) |
| 15 | `swa_ring_no_collision` | Collision-free SWA circular ring (`C >= W + M`) for Hybrid SWA+Global models in Strict $O(1)$ mode |
| 16 | `np4p1_neg_absorption_exact` | Exact sign-plane absorption & escape splitting in `MODE_D_NP4P1` (`(4*c4 + 2*ps_pol - 31) + 4*dk = w`) |
| 17 | `np4p1_swar_bias31_no_carry` | Carry-free SWAR signed-bias `-31` trick (`(u + 97) ^ 128 == u - 31`, `u + 97 < 256`) |
| 18 | `spec_chain_greedy_bounds` | Speculative greedy verification forward progress and bounded KV writes (`1 <= emitted <= K + 1`) |
| 19–20 | `zp4_odd_lattice_split_exact`, `zp4_swar_bias15_no_carry` | Zero-Polar `MODE_E_ZP4` odd-lattice decomposition & carry-free `-15` SWAR across all 16 nibbles |
| 21–23 | `prefill_async_pingpong_disjoint`, `streamk_mbatch_partials_in_bounds`, `igemm_v4_k64_xor_swizzle_bijection` | Race-free async prefill ping-pong, analytical `M=2..16` Stream-K partial bounds & `K_STAGE=64` XOR swizzle |
| 24–25 | `tree_kv_compact_in_place_safe`, `mxfp4_e2m1_sign_mag_bound` | Collision-free tree KV compaction & `sm_120a` `e2m1` MXFP4 bounds |
| 26 | `paged_prefix_pool_disjoint_writable_pages` | Zero-VRAM `PagedPrefixPool` writable-page disjointness & lossless ephemeral release |
| 27 | `np4p1_swar_em8_pack_exact` | Exhaustive 256-case SWAR escape-mask packing (`swar_pack_em8_u32`) & branchless `dk` exactness |
| 28–30 | `fitq2_factored_centre_exact`, `fitq2_tile_partition_exact`, `fitq2_swar_odd_i8_exact` | `MODE_F_FITQ2` factored-centre dot identity, `16×16` tile partition cover & zero-carry `-3` SWAR unpack |

---

## Quick Start

### 1. Build Native Libraries

By default, builds a portable 5-architecture zero-spill fatbin (`sm_80, sm_86, sm_89, sm_90a, sm_120a` + `compute_80` PTX) into `build/krt_cuda.{dll,so}` and `build/pclq_rt_cpu.{dll,so}`. For fast single-GPU local builds, set `CUDA_ARCH=sm_120a` (or `sm_89`, `sm_86`, etc.).

```bat
:: Windows (MSVC x64 + CUDA Toolkit; set NOESIS_HALO_DIR to optionally build noesis_halo.dll v2/v3)
scripts\build_windows.bat
```

```bash
# Linux (GCC + CUDA Toolkit; set NOESIS_HALO_DIR to optionally build libnoesis_halo.so v2/v3)
bash scripts/build_linux.sh
```

### 2. Verify (CPU, Lean 4 & GPU Parity)

```bash
# 1. CPU-only unit, bundled-table, gateway, prefix-pool & invariant suites (0 bytes VRAM)
python tests/test_krt_v2_cpu.py
python tests/test_krt_v3_cpu.py
python tests/test_krt_v4_cpu.py
python tests/test_krt_v5_cpu.py
python tests/test_krt_v5_gateway_cpu.py
python -m krt.serve_pclq_openai --selftest

# 2. Lean 4 formal proofs (30 theorems, 0 warnings, standard axioms only)
cd formal && lake env lean PclqRtInvariants.lean

# 3. GPU kernel, Pure C++ Engine v3/v4/v5, FITQ2/Fused-ZP4 & MXFP4 parity suites
python tests/test_krt_v2_gpu.py
python tests/test_krt_v3_gpu.py
python tests/test_krt_v4_gpu.py
python tests/test_krt_v5_gpu.py
python tests/test_krt_v5_fitq2_gpu.py
```

### 3. Launch OpenAI-Compatible Server (`krt-serve`)

Standalone PCLQ models default automatically to Full $O(T)$ Paged KV (`--memory-mode auto` → `full`), `MODE_D_NP4P1` (`--weight-mode auto`), CUDA-Graph speculative verification (`--speculative auto`), and bundled lookup tables (`tables/pclq_n16k_*.bin` + `model_dir` fallback). `PCLQ × Noesis-Halo` bundles auto-activate Noesis-Halo v2/v3, or pass `--memory-mode noesis_halo_v3` explicitly to run any PCLQ model in Strict Total-$O(1)$ mode:

```bash
# Default: Standalone PCLQ model (Full O(T) Paged KV + NP4P1 + CUDA-Graph Speculative)
krt-serve \
  --model-dir /path/to/pclq-ckpt \
  --base-dir  /path/to/base-model \
  --kv-dtype fp8 \
  --lm-head-dtype q4 \
  --weight-mode auto \
  --speculative auto \
  --max-seq 32768

# Optional: PCLQ x Noesis-Halo v3 (auto-detected on Halo bundles, or explicit opt-in)
krt-serve \
  --model-dir /path/to/pclq-noesis-halo-ckpt \
  --base-dir  /path/to/base-model \
  --memory-mode noesis_halo_v3 \
  --kv-dtype fp8 \
  --lm-head-dtype q4
```

| Flag | Default | Options / Description |
| :--- | :---: | :--- |
| `--weight-mode` | `auto` | `auto` (`np4p1` for 4b, `zp4` for 1.5–2b), `np4p1`, `zp4`, `bp3e4`, `g2` |
| `--speculative` | `auto` | `auto` (enables $O(1)$ `MultiBranchTreeDrafter` `M=2..16` on `NP4P1`/`ZP4` Full $O(T)$), `tree`, `ngram`, `none` |
| `--memory-mode` | `auto` | `auto` (`full` for standalone PCLQ; `noesis_halo_v2`/`v3` on Halo bundles), `full`, `noesis_halo`, `noesis_halo_v2`, `noesis_halo_v3` |
| `--kv-dtype` | `fp8` | `bf16`, `fp8`, `int8`, `q4` — Paged KV element format (both Full $O(T)$ and Halo Tier-0 Desk) |
| `--lm-head-dtype` | `q4` | `q4` (zero-borrow group-64 DP4A, `0.68 GiB`) or `int8` (`1.25 GiB`) |
| `--lut-backend` | `auto` | `auto` (20-ms cached micro-autotuner), `smem`, `regl0`, `l1tex`, `dual`, `4w_smem`, `4w_l1tex`, `4w_dual` |
| `--sparse-kv-topk` | `0` | Dense $O(T)$ default; `> 0` enables 2-Stage 128D sparse KV page pruning (`ctx >= 32K`) |
| `--dialect` / `--print-client-config` | `auto` / `None` | Multi-dialect parser (`auto\|muse_atem\|hermes_qwen\|generic_chat`) & client config snippet printer (`claude-code\|codex\|pi\|opencode\|cline\|aider\|openhands\|lm-eval`) |
| `--noesis-halo-gist` / `--halo-v3-lattice` / `--tier4-index` | `auto` / `off` | Optional `noesis_halo_gist` SafeTensors path, v3 `EpistemicCrystalLattice` bridge, and GPU Tier-4 `FilteredAnnIndex` sidecar |
| `--max-seq` / `--prefill-chunk` | `0` (auto) / `1024` | Auto-sized WDDM-safe context ceiling (up to `32768`) and chunked prefill block size |
| `--reasoning-effort` / `--audit-jsonl` | `medium` / `None` | Default reasoning effort (`low/medium/high/xhigh`) and optional per-request JSONL speed/audit log |

---

## Repository Layout

```text
kumiko-runtime/
├── csrc/
│   ├── krt_arch_hal.cuh            # Cross-GPU HAL, Persisting L2, PTX & 3-tier LUT primitives
│   ├── krt_fitq2_igemm_v5.cuh      # v5 Pure-Bit Zero-Unpack ZP4 Prefill & MODE_F_FITQ2 kernels
│   ├── krt_rt_kv_pruner.cuh        # Option 1 long-context AABB/Centroid (+ optional OptiX) KV pruner
│   ├── krt_rt_plugin_abi.h         # Optional OptiX 8/9 RT-Core dynamic plugin C ABI
│   ├── krt_spatial_index.cuh       # Unified CUDA 2-Stage 128D IVF + 4x3D Filtered ANN / Prefix / VLA
│   ├── krt_moe.cuh                 # Sparse MoE FP32 Router Top-K & Weighted Combine kernels
│   ├── krt_paged_kv_attn.cuh       # Full O(T), Tree16 KV Compaction & Halo Desk/SWA Ring Paged KV Flash
│   ├── krt_layer_engine.cuh        # Pure C++/CUDA v2–v5 full-model decode/verify/prefill engine
│   ├── krt_kernels.cu              # Cross-GPU CUDA kernel suite (R1..R4, LM-Head, v1–v5 C API)
│   ├── noesis_halo.def             # Optional Windows DLL export definition for Noesis-Halo v2/v3
│   ├── optix_plugin/               # Optional OptiX 8/9 RT-Core reference plugin source
│   ├── pclq_sm120.cu               # Legacy v1 Blackwell reference source
│   └── pclq_rt_transcode_cpu.cpp   # Multi-threaded C++17/OpenMP PCLQ-RT & FITQ2 transcoder
├── krt/
│   ├── gateway/                    # Universal multi-protocol HTTP/SSE gateway (Chat/Responses/Anthropic/Completions)
│   ├── krt_device.py               # Native loader, DeviceProfile, Persisting L2 & autotuner cache
│   ├── krt_kv_cache.py             # Option 1 Full O(T) PagedKvCache (bf16/fp8/int8/q4)
│   ├── krt_prefix_pool.py          # Zero-VRAM 16-token Radix/LRU PagedPrefixPool (Theorem 26)
│   ├── krt_noesis_halo.py          # Optional Noesis-Halo v2/v3 Strict Total-O(1) bridge & bundle loader
│   ├── krt_spatial_index.py        # Python wrappers for Filtered ANN, Prefix/Interval, Macro-Block & VLA
│   ├── krt_moe.py                  # Sparse MoE router & combine Python wrapper
│   ├── krt_speculative.py          # Zero-VRAM Multi-Branch Tree (M<=16) & N-gram speculative drafter
│   ├── pclq_tables.py              # Binary PCLQ table loader & canonical LUT builder
│   ├── pclq_math.py                # 2-pass strided Hadamard Q_L & quantization math
│   ├── pclq_rt_format.py           # Zero-loss PCLQ-RT transcoder + ZP4/NP4P1/FITQ2/MXFP4 codecs
│   ├── pclq_muse_io.py             # Sharded safetensors streaming I/O
│   ├── pclq_runtime.py             # KumikoRuntime v5 (Standalone Full O(T) default + optional Halo v2/v3)
│   └── serve_pclq_openai.py        # Universal multi-protocol HTTP server (`krt-serve`)
├── formal/
│   ├── PclqRtInvariants.lean       # 30 axiom-clean Lean 4 formal proofs (v1–v5)
│   └── lean-toolchain              # Pinned Lean 4 toolchain
├── tables/
│   └── pclq_n16k_*.bin             # 7 bundled DP160001 lookup tables (1.50/2.00/3.00/4.00/5.00/6.00/8.00 bpw)
├── rust/
│   ├── Cargo.toml                  # AVX-512 VNNI CPU companion crate
│   └── src/bin/pclq_cpu_gemv.rs    # Cold-L3 parity & throughput benchmark
├── tests/
│   ├── test_krt_v2_cpu.py          # v2 CPU-only unit & invariant verification suite
│   ├── test_krt_v2_gpu.py          # v2 GPU kernel & C++ engine parity suite
│   ├── test_krt_v3_cpu.py          # v3 CPU-only Halo v2/v3 bundle, ABI & invariance suite
│   ├── test_krt_v3_gpu.py          # v3 GPU Halo, SWA ring, MoE & Gate RT-0 parity suite
│   ├── test_krt_v4_cpu.py          # v4 CPU-only 7 bundled tables, ps_fast_tbl, O(1) N-gram & NP4P1 suite
│   ├── test_krt_v4_gpu.py          # v4 GPU NP4P1/BP3E4 parity & CUDA-Graph M=2..8 spec_step suite
│   ├── test_krt_v5_cpu.py          # v5 CPU-only ZP4/EM8 SWAR, MIT hygiene, repack, Tree16 & MXFP4 suite
│   ├── test_krt_v5_gateway_cpu.py  # v5 CPU-only multi-protocol Gateway, live SSE & PagedPrefixPool suite
│   ├── test_krt_v5_gpu.py          # v5 GPU ZP4/NP4P1, K_STAGE=64 async prefill, Tree16+compact & MXFP4 suite
│   └── test_krt_v5_fitq2_gpu.py    # v5 GPU Pure-Bit Zero-Unpack ZP4 & MODE_F_FITQ2 parity/speed suite
├── docs/
│   ├── architecture_v1.md          # v1 architecture specification
│   ├── architecture_v2.md          # v2 cross-GPU architecture specification
│   ├── architecture_v3.md          # v3 unified architecture (Halo v2/v3, Spatial Index, Looped/MoE)
│   ├── architecture_v4.md          # v4 high-throughput engine (NP4P1, ps_fast_tbl, 4-stage IGEMM, Spec Graph)
│   ├── architecture_v5.md          # v5 Zero-Polar ZP4, FITQ2, Zero-Stack NP4P1, TC Tree16 & MXFP4
│   ├── architecture_v5_harness_gateway.md # v5 Universal Multi-Protocol Agent & Eval Harness Gateway design
│   ├── architecture_memory_rt_and_noesis.md # Orthogonal 4-layer memory, RT Core & quantization design
│   ├── assets/logo/                # Official Kumiko vector brand assets (20 SVGs, light/dark/mono)
│   └── figures/                    # Vector SVG + 2x PNG architecture & theory diagrams
├── scripts/
│   ├── build_windows.bat           # MSVC + NVCC multi-arch fatbin build script
│   ├── build_linux.sh              # GCC + NVCC multi-arch fatbin build script
│   ├── bench_krt_v2.py             # End-to-end throughput & parity benchmark
│   ├── bench_krt_v5_5070ti.py      # v5 single-GPU benchmark (4.00/2.00 bpw + sm_120a MXFP4)
│   ├── profile_krt_v2_kernels.py   # Per-kernel micro-profiler (latency, GB/s, TOPS)
│   └── generate_figures.py         # CPU-only vector SVG + 2x PNG diagram generator
├── .github/
│   ├── ISSUE_TEMPLATE/             # Structured Bug Report & Feature Request issue forms
│   └── workflows/ci.yml            # CPU unit/selftest, Rust companion check & repo hygiene CI
├── CHANGELOG.md                    # Release history (Keep a Changelog)
├── CITATION.cff                    # Machine-readable citation metadata
├── CODE_OF_CONDUCT.md              # Contributor Covenant v2.1
├── CONTRIBUTING.md                 # Issue-only contribution policy (external PRs disabled)
├── LICENSE                         # MIT License (SPDX-License-Identifier: MIT)
├── NOTICE                          # Third-party model, SDK & ecosystem notices
├── SECURITY.md                     # Private vulnerability reporting & threat model
└── pyproject.toml                  # Python package metadata (MIT)
```

---

## Brand Assets

Official Kumiko Runtime vector logos are bundled under [`docs/assets/logo/`](docs/assets/logo/) in **Light** (`#0E2230` indigo + `#E8A900` amber), **Dark** (`#F3F3F2` off-white + `#FEF263` gold), and monochrome (**Black** / **White**) variants.

<table>
  <thead>
    <tr>
      <th align="center">Horizontal Lockup</th>
      <th align="center">Stacked Lockup</th>
      <th align="center">Symbol Mark</th>
      <th align="center">App Icons &amp; Favicons</th>
    </tr>
  </thead>
  <tbody>
    <tr>
      <td align="center" valign="middle" width="34%">
        <picture>
          <source media="(prefers-color-scheme: dark)" srcset="docs/assets/logo/logo-horizontal/kumiko-horizontal-dark.svg">
          <source media="(prefers-color-scheme: light)" srcset="docs/assets/logo/logo-horizontal/kumiko-horizontal-light.svg">
          <img alt="Kumiko Horizontal Logo" src="docs/assets/logo/logo-horizontal/kumiko-horizontal-light.svg" width="230">
        </picture>
        <br><sub><code>logo-horizontal/</code> (light, dark, black, white)</sub>
      </td>
      <td align="center" valign="middle" width="22%">
        <picture>
          <source media="(prefers-color-scheme: dark)" srcset="docs/assets/logo/logo-stacked/kumiko-stacked-dark.svg">
          <source media="(prefers-color-scheme: light)" srcset="docs/assets/logo/logo-stacked/kumiko-stacked-light.svg">
          <img alt="Kumiko Stacked Logo" src="docs/assets/logo/logo-stacked/kumiko-stacked-light.svg" width="84">
        </picture>
        <br><sub><code>logo-stacked/</code> (light, dark, black, white)</sub>
      </td>
      <td align="center" valign="middle" width="22%">
        <picture>
          <source media="(prefers-color-scheme: dark)" srcset="docs/assets/logo/symbol/kumiko-symbol-dark.svg">
          <source media="(prefers-color-scheme: light)" srcset="docs/assets/logo/symbol/kumiko-symbol-light.svg">
          <img alt="Kumiko Symbol Mark" src="docs/assets/logo/symbol/kumiko-symbol-light.svg" width="82">
        </picture>
        <br><sub><code>symbol/</code> (standard &amp; small, 4 tones)</sub>
      </td>
      <td align="center" valign="middle" width="22%">
        <img alt="Kumiko Square Icon" src="docs/assets/logo/icon/kumiko-icon-square.svg" width="64">&nbsp;&nbsp;<img alt="Kumiko Rounded Icon" src="docs/assets/logo/icon/kumiko-icon-rounded.svg" width="64">
        <br><sub><code>icon/</code> (square, rounded, 16px &amp; 32px)</sub>
      </td>
    </tr>
  </tbody>
</table>

---

## Paper & Citation

- **PCLQ v1.0 Preprint (EN / JA + Lean 4 proofs & evaluation artifacts):** [Altena-Works/research — `pclq/`](https://github.com/Altena-Works/research/tree/main/pclq)
- **Quantized 30B Reference Checkpoints (`2.00 / 4.00 / 5.00 / 6.00 bpw`, $L=16$):** [4ltena/Muse-Glimmer-1.5-30B-PCLQ](https://huggingface.co/4ltena/Muse-Glimmer-1.5-30B-PCLQ)
- **Citation Metadata:** See [`CITATION.cff`](CITATION.cff) or use GitHub's **Cite this repository** button.

---

## Contributing & Security

- **Pull Requests:** External pull requests are disabled on this repository (`collaborators_only`). Bug reports, hardware parity evidence, and feature proposals are welcome via [GitHub Issues](https://github.com/Altena-Works/kumiko-runtime/issues). See [`CONTRIBUTING.md`](CONTRIBUTING.md) and [`CODE_OF_CONDUCT.md`](CODE_OF_CONDUCT.md).
- **Security:** Please report vulnerabilities privately through [GitHub Private Vulnerability Reporting](https://github.com/Altena-Works/kumiko-runtime/security/advisories/new). See [`SECURITY.md`](SECURITY.md).
- **Release History:** See [`CHANGELOG.md`](CHANGELOG.md).

---

## License

**MIT License (`MIT`)** — `SPDX-License-Identifier: MIT` (fully open-source, OSI-approved).

- Copyright (c) 2026-2027 Altena Works. Full verbatim terms in [`LICENSE`](LICENSE); third-party model, SDK, and ecosystem notices in [`NOTICE`](NOTICE).
- Commercial use, modification, redistribution, and sublicensing are permitted without restriction under the standard MIT License.
- Quantized checkpoints derived from third-party pretrained models preserve all upstream backbone licenses intact.

---

<div align="center">
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/logo/symbol/kumiko-symbol-small-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/logo/symbol/kumiko-symbol-small-light.svg">
    <img alt="Kumiko Mark" src="docs/assets/logo/symbol/kumiko-symbol-small-light.svg" width="30">
  </picture>
  <br>
  <sub>
    <a href="docs/architecture_v5.md">Architecture v5</a> &nbsp;&middot;&nbsp;
    <a href="docs/architecture_v4.md">Architecture v4</a> &nbsp;&middot;&nbsp;
    <a href="docs/architecture_v3.md">Architecture v3</a> &nbsp;&middot;&nbsp;
    <a href="docs/architecture_memory_rt_and_noesis.md">Memory / RT / Noesis Design</a> &nbsp;&middot;&nbsp;
    <a href="https://github.com/Altena-Works/research/tree/main/pclq">PCLQ Preprint</a> &nbsp;&middot;&nbsp;
    <a href="formal/PclqRtInvariants.lean">Lean 4 Proofs (30)</a> &nbsp;&middot;&nbsp;
    <a href="CONTRIBUTING.md">Contributing</a> &nbsp;&middot;&nbsp;
    <a href="SECURITY.md">Security</a> &nbsp;&middot;&nbsp;
    <a href="CHANGELOG.md">Changelog</a> &nbsp;&middot;&nbsp;
    <a href="LICENSE">License (MIT)</a>
  </sub>
</div>
