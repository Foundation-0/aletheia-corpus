<div align="center">
  <br>
  <picture>
    <source media="(prefers-color-scheme: dark)" srcset="docs/assets/logo/logo-horizontal/kumiko-horizontal-dark.svg">
    <source media="(prefers-color-scheme: light)" srcset="docs/assets/logo/logo-horizontal/kumiko-horizontal-light.svg">
    <img alt="KUMIKO — Kumiko Runtime (krt) v4" src="docs/assets/logo/logo-horizontal/kumiko-horizontal-light.svg" width="440">
  </picture>
  <br><br>
  <strong>Cross-GPU, Hardware-Adaptive Single-GPU Inference Runtime for Polar-Coded Lattice Quantization (<code>N = 16,384</code>)</strong>
  <br>
  <sub>Ampere (<code>sm_80</code> / <code>sm_86</code>) &middot; Ada (<code>sm_89</code>) &middot; Hopper (<code>sm_90a</code>) &middot; Blackwell (<code>sm_100a</code> / <code>sm_120</code>) &middot; AVX-512 VNNI Companion</sub>
  <br><br>
  <a href="https://github.com/Altena-Works/kumiko-runtime/actions/workflows/ci.yml"><img alt="CI" src="https://github.com/Altena-Works/kumiko-runtime/actions/workflows/ci.yml/badge.svg"></a>
  <a href="LICENSE"><img alt="License: MIT" src="https://img.shields.io/badge/License-MIT-2B8A6E.svg"></a>
  <a href="formal/PclqRtInvariants.lean"><img alt="Lean 4.36.0: 18 Theorems" src="https://img.shields.io/badge/Lean%204.36.0-18%20Theorems-2B8A6E.svg"></a>
  <a href="https://github.com/Altena-Works/research/tree/main/pclq"><img alt="Preprint: PCLQ v1.0" src="https://img.shields.io/badge/Preprint-PCLQ%20v1.0-3B73B9.svg"></a>
  <a href="https://huggingface.co/4ltena/Muse-Glimmer-1.5-30B-PCLQ"><img alt="Hugging Face: Muse-Glimmer-1.5-30B-PCLQ" src="https://img.shields.io/badge/Hugging%20Face-30B--PCLQ-E8A900.svg"></a>
  <br><br>
  <a href="#whats-new-in-v4">What's New in v4</a> &nbsp;&middot;&nbsp;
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

**Kumiko Runtime (`krt`) v4** executes **Polar-Coded Lattice Quantization (PCLQ, $N = 16{,}384$)** checkpoints on a single GPU with **0.000000 dB archive parity**, zero PyTorch eager layer overhead, and bundled lookup tables (`tables/pclq_n16k_*.bin`, zero external table downloads). Building on v3's 4-layer architecture (Option 1 Full $O(T)$ Paged KV default + optional **Noesis-Halo v2/v3** Strict Total-$O(1)$ memory, Unified Spatial Index Engine, and Looped/MoE primitives), **v4 introduces zero-loss `MODE_D_NP4P1` single-plane Polar kernels, precomputed 16 KB `ps_fast_tbl` PDEP tables, 4-stage XOR-swizzled `ldmatrix` IGEMM, and CUDA-Graph `M = 2..8` speculative verification with an $O(1)$ incremental N-gram drafter**, backed by **18 axiom-clean Lean 4 formal proofs**.

| Codec & Parity | Cross-GPU Portability | Long-Context Memory (Selectable) | Formal Guarantees |
| :--- | :--- | :--- | :--- |
| **PCLQ ($N = 16{,}384$)**<br>Zero-loss `MODE_D_NP4P1` / `BP3E4` / `G2`<br>`0.000000 dB` exact decode + bundled `tables/` | **5-Arch Fatbin + PTX**<br>`sm_80 / 86 / 89 / 90a / 120`<br>`+ compute_80`, CUDA-Graph `M=1` & `M=2..8` | **Default: Full $O(T)$ Paged KV**<br>`BF16 / FP8 / INT8 / Q4_0`, 32-split Decode<br>**Optional: Noesis-Halo v2 / v3** ($O(1)$) | **18 Lean 4 Theorems**<br>0 warnings, 0 `sorry`<br>standard axioms only |

---

## What's New in v4

- **Zero-Loss `MODE_D_NP4P1` (`rt_mode = 4`, default) & `MODE_C_BP3E4` (`rt_mode = 3`)**: OpenMP in-memory repack eliminates Huffman serial bitstream dependencies, LUT warp divergence, and the second (`neg`) Polar plane via exact sign absorption $w = (4c_4 + 2\cdot ps_{\text{pol}} - 31) + 4\,dk_{\text{esc}}$ (`max_diff = 0.000000`, Lean 4 Theorems 16–17).
- **Precomputed 16 KB `ps_fast_tbl` & Compact `< 14 KiB` SASS**: Skips 74.4% zero-mask Polar words completely and replaces dynamic PDEP with a 15-op shift-only table; dynamic `sk_stride` scales narrow layers to 24–32 warps/SM.
- **CUDA-Graph `M = 2..8` Speculative Verification (`--speculative auto`)**: Fused `k_krt_streamk_np4p1_mbatch` + `k_krt_gqa_tree_split_combine` + GPU argmax (`32 B` H2D) paired with an **$O(1)$ incremental suffix N-gram drafter** (`< 0.02 ms/step`), delivering exact token-for-token greedy parity.
- **Prefill & Long-Context Upgrades**: 4-stage `cp.async.cg` + 1-bit XOR-swizzled `ldmatrix` IGEMM (`k_krt_igemm_v2_128x128`), Unpack `Carveout = 100`, `R3 (M64)` tail bypass, `prefill_chunk = 1024`, Persisting L2 `missProp = Normal` (50% cap), `kv_n_splits = 32`, and 13-bit SMEM LUT for legacy `MODE_A_G2`.
- **Self-Contained Bundled Lookup Tables**: Ships all 5 `DP160001` tables (`tables/pclq_n16k_{1p50,2p00,3p00,4p00,8p00}b.bin`, `2.35 MiB` total) plus automatic `model_dir` fallback.

### Measured 30B Single-GPU Performance (`Muse-Glimmer-1.5-30B-PCLQ`, 4.00 bpw, $L=16$, 52 Layers)

Measured on a single **RTX 5070 Ti (`sm_120`, 16 GB VRAM)** with `FP8` Paged KV (`max_seq = 24,576`), `Q4_0` LM-Head, and default `MODE_D_NP4P1` (`14.19 GB` allocated / `14.41 GB` reserved):

| Workload | `krt` v3 (`MODE_A_G2`) | **`krt` v4 (`MODE_D_NP4P1`)** | Speedup |
| :--- | :---: | :---: | :---: |
| **Pure `M=1` Decode `@ctx=128`** (CUDA Graph) | `5.06 tok/s` (`197.5 ms`) | **`16.11 tok/s` (`62.08 ms`)** | **`3.18×`** |
| **Pure `M=1` Decode `@ctx=12,288`** (CUDA Graph) | `4.74 tok/s` (`211.1 ms`) | **`15.17 tok/s` (`65.90 ms`)** | **`3.20×`** |
| **12K Context KV Attention Overhead** | `+13.6 ms/tok` | **`+3.82 ms/tok`** | **`3.56×` lower** |
| **Speculative Decode (Code Refactor, 192 tok, 100% exact)** | `5.06 tok/s` | **`61.40 tok/s`** (`165` acc / `24` steps) | **`12.1×`** (`3.83×` vs v4 `M=1`) |
| **Prefill Tail `M=20`** | `~2,700 ms` (`~7.4 tok/s`) | **`178.44 ms` (`112.08 tok/s`)** | **`~15.1×`** |
| **Prefill `M=512` / `M=1,024` / `M=2,048`** | `~660–785 tok/s` | **`1,646` / `1,898` / `1,739 tok/s`** | **`2.2–2.9×`** |
| **Prefill `M=12,288`** | `~660–730 tok/s` | **`1,321 tok/s` (`9.30 s`)** | **`~1.9–2.0×`** |

*(See [`docs/architecture_v4.md`](docs/architecture_v4.md) for the full kernel & math specification.)*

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

| Regime | Batch `M` | Primary Kernels | Key v2 Capabilities |
| :--- | :---: | :--- | :--- |
| **Input Prep** | Any `M` | `k_krt_prep_i8_blk`, `k_krt_prep_multi_i8_blk`, `k_krt_postnorm_res_add` | SMEM-adaptive 2-pass Hadamard $Q_L$ (`FP32` SMEM → `FP16` SMEM up to `K = 49,152` → L2-tiled fallback); centered (`1+w`) & standard RMSNorm |
| **R1: Decode** | `M = 1` | `k_krt_streamk_np4p1_m1`, `k_krt_streamk_bp3e4_m1`, `k_krt_streamk_multi_m1` | Default zero-loss `MODE_D_NP4P1` (`<14 KiB` SASS, 16 KB `ps_fast_tbl`, dynamic `sk_stride`, 24–32 warps/SM) + `MODE_C_BP3E4` + legacy `MODE_A_G2` (13-bit SMEM LUT & 4 auto-tuned LUT backends) |
| **R2: Speculative** | `M = 2..8` (`..16`) | `k_krt_streamk_np4p1_mbatch`, `k_krt_gqa_tree_split_combine`, `k_krt_mma_m16` | CUDA-Graph-captured `krt_engine_spec_step` verifying 2–8 draft tokens in 1× `NP4P1` weight pass + GPU argmax (`32 B` H2D) with $O(1)$ incremental N-gram / Prompt-Lookup drafter |
| **R3 / R4: Prefill** | `M > 8` | `k_krt_unpack_np4p1_nk` + `k_krt_igemm_v2_128x128` | Unpack `Carveout = 100` (carry-free `-31` SWAR) + 4-stage `cp.async.cg` + 1-bit XOR SMEM swizzle + `ldmatrix.x4/x2` + 1-sync/K-step + L2 Z-order CTA swizzling (`GROUP_M = 8`, `prefill_chunk = 1024`) |
| **LM-Head & Argmax** | Any `M` | `k_krt_q4_lmhead_softcap`, `k_krt_int8_lmhead_softcap`, `k_krt_argmax_f32` | Zero-borrow `Q4_0` group-64 DP4A (`0.68 GiB` vs `1.25 GiB` INT8) + fused `output_multiplier` / `softcap * tanh` + deterministic GPU Argmax |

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

All 18 invariants in [formal/PclqRtInvariants.lean](formal/PclqRtInvariants.lean) compile with **0 warnings**, **0 `sorry` / `admit` / `native_decide`**, and standard Lean 4 kernel axioms only (`propext`, `Classical.choice`, `Quot.sound`):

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

---

## Quick Start

### 1. Build Native Libraries

By default, builds a portable 5-architecture zero-spill fatbin (`sm_80, sm_86, sm_89, sm_90a, sm_120` + `compute_80` PTX) into `build/krt_cuda.{dll,so}` and `build/pclq_rt_cpu.{dll,so}`. For fast single-GPU local builds, set `CUDA_ARCH=sm_120` (or `sm_89`, `sm_86`, etc.).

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
# 1. CPU-only unit, bundled-table, bundle detection & invariant suites (0 bytes VRAM)
python tests/test_krt_v2_cpu.py
python tests/test_krt_v3_cpu.py
python tests/test_krt_v4_cpu.py
python -m krt.serve_pclq_openai --selftest

# 2. Lean 4 formal proofs (18 theorems, 0 warnings, standard axioms only)
cd formal && lake env lean PclqRtInvariants.lean

# 3. GPU kernel, Pure C++ Engine v3/v4, Speculative Graph & Gate RT-0 parity suites
python tests/test_krt_v2_gpu.py
python tests/test_krt_v3_gpu.py
python tests/test_krt_v4_gpu.py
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
| `--weight-mode` | `auto` | `auto` (`np4p1`, fastest, zero-loss), `np4p1`, `bp3e4`, `g2` (minimal VRAM, 13-bit LUT) |
| `--speculative` | `auto` | `auto` (enables $O(1)$ N-gram + CUDA-Graph `M=2..8` on `NP4P1` Full $O(T)$), `ngram`, `none` (`--spec-max-draft 7`) |
| `--memory-mode` | `auto` | `auto` (`full` for standalone PCLQ; `noesis_halo_v2`/`v3` on Halo bundles), `full`, `noesis_halo`, `noesis_halo_v2`, `noesis_halo_v3` |
| `--kv-dtype` | `fp8` | `bf16`, `fp8`, `int8`, `q4` — Paged KV element format (both Full $O(T)$ and Halo Tier-0 Desk) |
| `--lm-head-dtype` | `q4` | `q4` (zero-borrow group-64 DP4A, `0.68 GiB`) or `int8` (`1.25 GiB`) |
| `--lut-backend` | `auto` | `auto` (20-ms cached micro-autotuner), `smem`, `regl0`, `l1tex`, `dual`, `4w_smem`, `4w_l1tex`, `4w_dual` |
| `--sparse-kv-topk` | `0` | `0` = full dense $O(T)$ attention; `> 0` enables Option 1 Key-Centroid + 2-Stage 128D page pruning |
| `--noesis-halo-gist` / `--halo-v3-lattice` / `--tier4-index` | `auto` / `off` | Optional `noesis_halo_gist` SafeTensors path, v3 `EpistemicCrystalLattice` bridge, and GPU Tier-4 `FilteredAnnIndex` sidecar |
| `--max-seq` / `--prefill-chunk` | `32768` / `1024` | Maximum sequence context (Full $O(T)$ mode) and chunked prefill block size |
| `--reasoning-effort` / `--audit-jsonl` | `medium` / `None` | Default reasoning effort (`low/medium/high/xhigh`) and optional per-request JSONL speed/audit log |

---

## Repository Layout

```text
kumiko-runtime/
