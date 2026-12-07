# PREREG-S114-AMENDMENT2: `HoloSphere-V3` Zero-Embedding `T = 8192` (`15M -> 50M`) 4-Row Ablation Protocol

- **Protocol ID:** `PREREG-S114-AMENDMENT2-V3-T8192-SCALEUP-V1`
- **Status:** `LOCKED_PRE_RUN` (pre-run SHA-256 recorded in `verification/AUDIT_LOG.md` strictly prior to any Slot-6 GPU execution)
- **Parent Protocols (Frozen & Untouched):**
  - `PREREG_S114_SILISPHERE_FUSED_ENTITY.md` (`SHA-256: 5fa927a06933c3cff057b65f75c1d2f190e10f1e420303d582dfb7c802ee69a4`)
  - `PREREG_S114_AMENDMENT1_S107_S108_CONVERGENCE.md` (`SHA-256: b661b54359dacd455813f4d83e6547e0a89036afb6d527566c2a97f905e89a12`)
- **Executable Harness:** `track-s114-holosphere-geometry-silicon/v3_scaleup/holosphere_v3_ablation.py`
- **Upstream Kernel Dependency:** `track-s117-holosphere-chunk32-bwd-and-h256/s117_track_a_custom_op.py` (`TORCH_LIBRARY(holosphere_s117)`, `chunk32_holosphere_layer`, `torch.compile(fullgraph=True)`) & `track-s116-holosphere-persistent-megakernel/s116_a16_hamming_ste.py` (`LinearA16BlockH4STE`, `SiliquantA16BlockH4STE`)
- **Target Hardware:** Single NVIDIA RTX 3080 Laptop GPU (`GA104M`, `sm_86`, `8,192 MiB` GDDR6 VRAM), executed strictly under `mlos` Zone-B hardware receipt discipline (`clean_hardware_run=true`, `anomalies=[]`).
- **Novelty Classification (Law 4):** `N1` (controlled 4-row factorial systems & scale-up synthesis combining verified `N1`/`N2` primitives: `H_256 x bent4` zero-VRAM byte injection, Step-0 Extended Hamming `[16,11,4]` `A_16 Block-H4` QAT with `int8` error-feedback momentum, `C=32` `S_fast` Woodbury checkpointing, and Relational Macro Holonomy `V_ring` with `23`-bit finite Gumbel `HardFMNMX`).

---

## 1. Scientific Scope & Factorial 4-Row Design (`CS-08 <= 0.5%`)

Every row trains on identical deterministic UTF-8 byte windows (`V = 260`: `256` UTF-8 bytes + `BOS=256, EOS=257, PAD=258, MASK=259`), identical seeds `{42, 137, 2026}`, and identical sequence length `T = 8192` (`256` chunks of `C = 32`). Every block linear projection in all 4 rows satisfies `in_features % 32 == 0` so Step-0 `A_16 Block-H4` IMMA quantization applies without padding distortion.

| Row | Architecture | Input Embedding | Core Mixing & Memory | Quantization / Optimizer |
| :--- | :--- | :--- | :--- | :--- |
| **Row 0** | `Row0_RoPE_nGPT` | Dense `nn.Embedding(260, D)` (`V*D` params) | RoPE-2D nGPT causal SDPA + SwiGLU (`O(T)` KV cache) | BF16 / FP32 AdamW |
| **Row 1** | `Row1_CayleySU2` | Dense `nn.Embedding(260, D)` (`V*D` params) | Trig-free rational Cayley `SU(2)` covariant `Q/K/V/O` holonomy (`r_max=1.5`) + SwiGLU | BF16 / FP32 AdamW |
| **Row 2** | `Row2_Step0_A16BlockH4_Int8EF` | Dense `nn.Embedding(260, D)` (`V*D` params) | Identical to Row 1, with Step-0 `LinearA16BlockH4STE` (`0.5 * scale`, `[16,11,4]` `H_4`) across all block & head linears | Step-0 `A_16` STE + `A16Int8ErrorFeedbackAdamW` (`W10-OBS-54`) |
| **Row 3** | `Row3_HoloSphereV3_UnifiedCellOp` | **`H_256 x bent4` Zero-VRAM Injection (`0` params, `0 B` table, `0/2048` const warps)** | `CayleySU2` + `S_fast` `Chunk32` Woodbury (`holosphere_s117::chunk32_fwd`) + `HardFMNMX` `23`-bit finite Gumbel (`W10-OBS-56`) + Relational `Delta U_{L_k} = U_{tau_1} U_{tau_0}^dagger` `V_ring` w/ `T S^3` tangent STE (`W10-OBS-60`) + SwiGLU (`O(1)` state) | Step-0 `A_16` STE + `A16Int8ErrorFeedbackAdamW` (`W10-OBS-54`) |

---

## 2. Verified Exact `CS-08 <= 0.5%` Non-Embedding Parameter Parity (`15M` & `50M`)

All counts below are verified identically by both the pure-stdlib analytical oracle (`holosphere_v3_ablation.py --budget-json`, SHA-256 `f72671a23dba2401117bba4847026cab0e743c38275ed1cbb53db7c9030530cf`) and live instantiated PyTorch `nn.Module` models (`0` parameter discrepancy).

### 2.1 `15M` Scale (`D = 512, H = 16, L = 6, V = 260, C = 32`)
- **Max `|CS-08|` non-embedding diff:** **`0.3166%`** (`<= 0.5000%` PASS; Row 3 has strictly fewer non-embedding and total parameters than Row 0).

| Row | `d_ff` (`%32=0`) | Input Embed Params | Non-Embedding Params | Total Params | `CS-08` Non-Emb Delta vs Row 0 |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `Row0_RoPE_nGPT` | `960` | `133,120` | `15,281,153` | `15,414,273` | `0.0000%` |
| `Row1_CayleySU2` | `832` | `133,120` | `15,281,921` | `15,415,041` | `+0.0050%` |
| `Row2_Step0_A16BlockH4_Int8EF` | `832` | `133,120` | `15,281,921` | `15,415,041` | `+0.0050%` |
| **`Row3_HoloSphereV3_UnifiedCellOp`** | `800` | **`0`** | `15,232,769` | `15,232,769` | **`-0.3166%`** |

### 2.2 `50M` Scale (`D = 768, H = 24, L = 10, V = 260, C = 32`)
- **Max `|CS-08|` non-embedding diff:** **`0.1258%`** (`<= 0.5000%` PASS; Row 3 has strictly fewer total parameters than Row 0).

| Row | `d_ff` (`%32=0`) | Input Embed Params | Non-Embedding Params | Total Params | `CS-08` Non-Emb Delta vs Row 0 |
| :--- | ---: | ---: | ---: | ---: | ---: |
| `Row0_RoPE_nGPT` | `1152` | `199,680` | `50,357,761` | `50,557,441` | `0.0000%` |
| `Row1_CayleySU2` | `960` | `199,680` | `50,359,681` | `50,559,361` | `+0.0038%` |
| `Row2_Step0_A16BlockH4_Int8EF` | `960` | `199,680` | `50,359,681` | `50,559,361` | `+0.0038%` |
| **`Row3_HoloSphereV3_UnifiedCellOp`** | `928` | **`0`** | `50,421,121` | `50,421,121` | **`+0.1258%`** |

*(Honest Law-2b Note: On raw UTF-8 byte vocabulary `V = 260`, dense `tok_emb` is modest (`520 KiB`–`780 KiB` FP32), while `lm_head(D -> 260)` is retained identically across all 4 rows. The structural advantage of `H_256 x bent4` is `0` learnable input-embedding parameters, `0 B` lookup-table VRAM, exact step-0 pairwise orthogonality on `S^{31}` per warp, and `0/2048` constant warps — with zero embedding scaling penalty if extended to larger byte-pair/wordpiece vocabularies.)*

---

## 3. Exact `8 GiB` RTX 3080 (`GA104M`) `T = 8192` VRAM Budget (`< 6.5 GiB` Ceiling)

Hard physical VRAM limit: `8,192.0 MiB` (`8.000 GiB`). Strict pre-registered training peak ceiling: **`6,656.0 MiB` (`6.500 GiB`)**. Every estimate below includes FP32 master weights + packed `A_16` inference mirror, BF16 gradients, `int8` error-feedback AdamW (and conservative FP32 AdamW sensitivity), `Chunk32` Woodbury checkpoints (`S_ckpt` FP16 + `U_ckpt` FP32 + `x_int8` + head scales), active FFN/Chunk32 workspace with per-layer FFN checkpointing, 256-token tiled FP32 cross-entropy logits, `512 MiB` CUDA context reserve, and `15%` dynamic allocator fragmentation margin.

| Config (`T = 8192, C = 32`) | Naive Unchunked Act (MiB) | `Chunk32` Ckpt Total (MiB) | Act Cut | Peak VRAM `int8`-EF (GiB) | Peak VRAM FP32-Opt (GiB) | Headroom `< 6.5 GiB` (MiB) | Row 3 `O(1)` vs Row 0 KV State (MiB) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **`15M` (`B=4, D=512, L=6`)** | `7,680.00` | `306.00` | `25.10x` | **`1.311`** (`1,342.60 MiB`) | `1.366` | **`5,313.40`** | `1.03` vs `384.00` (`372.36x`) |
| **`S117 Ref` (`B=4, D=512, L=12`)** | `15,360.00` | `612.00` | `25.10x` | **`1.794`** (`1,837.20 MiB`) | `1.902` | **`4,818.80`** | `2.06` vs `768.00` (`372.36x`) |
| **`50M` (`B=2, D=768, L=10`)** | `9,600.00` | `382.50` | `25.10x` | **`1.640`** (`1,678.88 MiB`) | `1.821` | **`4,977.12`** | `1.29` vs `480.00` (`372.36x`) |
| **`50M` (`B=1, D=768, L=10`)** | `4,800.00` | `191.25` | `25.10x` | **`1.321`** (`1,352.40 MiB`) | `1.503` | **`5,303.60`** | `0.64` vs `240.00` (`372.36x`) |

*(Law-2b Baseline Honesty: Row 0 `RoPE-nGPT` with naive materialized `[B, H, T, T]` attention requires `6,144–8,192 MiB` for a single layer and OOMs `GA104M`; in live Slot-6 execution Row 0 MUST be run with FlashAttention / PyTorch `scaled_dot_product_attention` memory-efficient backend so Row 0 is given its strongest fair `O(T)` training steelman, while its inference KV cache remains strictly `O(T)` (`384–480 MiB`) vs Row 3's `O(1)` (`1.03–1.29 MiB`).)*

---

## 4. Literal Pre-Registered Pass, Partial & Kill Gates

All gates are evaluated literally with zero post-hoc threshold adjustment (`3` seeds `{42, 137, 2026}`, paired Student-$t$ with Holm-Bonferroni correction across confirmatory pairs):

1. **`V3-G1` (Native `T = 8192` Hardware & Memory Gate — Mandatory):**
   - Row 3 runs end-to-end training at `T = 8192` (`15M B=4` and `50M B=2` or `B=1`) under `mlos --zone B` (`clean_hardware_run=true`, `anomalies=[]`) with measured peak GPU memory strictly **`< 6.5 GiB` (`6,656 MiB`)**, `0` OOMs, `0` NaN/Inf losses or gradients, and `0` input-embedding parameters (`H_256 x bent4`).
2. **`V3-G2` (Step-0 `A_16 Block-H4` QAT Stability Gate — Row 2 vs Row 1):**
   - Step-0 `SiliquantA16BlockH4STE` + `A16Int8ErrorFeedbackAdamW` (Row 2) stays within **`<= +0.08 BPB`** of BF16/FP32 `CayleySU2` (Row 1) at equal step budget on `T = 8192` evaluation, and exported `uint64_t` `A_16` weights verify **`0` Extended Hamming `[16,11,4]` syndrome errors** across 100% of blocks.
3. **`V3-G3` (Unified `HoloSphere-V3` Long-Context Efficiency & Capability Gate — Row 3 vs Row 0):**
   - At `T = 8192` (`15M` & `50M`), Row 3 achieves:
     - **(a)** Tail-1024 byte-level UTF-8 BPB within **`<= Row 0 + 0.05 BPB`** (or strictly lower) at equal wall-clock time;
     - **(b)** Strictly lower measured inference `mJ/tok` at `T = 8192` and **`>= 100x` smaller inference state** (`1.03–1.29 MiB` vs `384–480 MiB` KV cache);
     - **(c)** On non-Abelian / scoped-macro OOD probes (`H16e_W_A5` / `H16e_M_S3`), strictly **`>= +20 pp`** mean accuracy over Row 0 (`RoPE-nGPT`).
4. **`V3-G4` (Explicit Falsification / Kill Conditions — Law 3):**
   - Record **`FALSIFIED`** if `V3-G1` fails (OOM `>= 6.5 GiB` or training divergence/NaN), OR if `H_256 x bent4` zero-embedding incurs `> +0.25 BPB` irreversible penalty vs Row 2 at converged `T = 8192`, OR if Step-0 `A_16` `int8` error-feedback degrades `> +0.25 BPB` vs Row 1.
   - Record **`PARTIAL`** if `V3-G1` + `V3-G2` pass and Row 3 passes memory/energy/state compression (`V3-G3b`/`V3-G3c`) while trailing FlashAttn Row 0 by `> +0.05 BPB` on natural UTF-8 (`V3-G3a`).
   - Record **`VERIFIED`** ONLY if ALL of `V3-G1`, `V3-G2`, and `V3-G3(a,b,c)` pass literally.

---

## 5. Pre-Run CPU Preflight Summary (`CUDA_VISIBLE_DEVICES=""`)

Before locking this amendment, `holosphere_v3_ablation.py` and `test_v3_scaleup_r5.py` passed strictly on CPU:
- Pure-stdlib `-I` x3 parity (`-I -B`, `-I -O -B`, `-I -B -W error`): bit-identical `--budget-json` (`payload_sha256 = f72671a23dba2401117bba4847026cab0e743c38275ed1cbb53db7c9030530cf`).
- `H_256 x bent4` vectorized XOR-fold zero-VRAM injection: `0.0` max error vs Track S117 scalar/torch references at `D=256` & `D=512`, `1.907e-6` Gram ortho error at `D=768`, `0/2048` constant warps (`max |warp_sum| = 8`).
- `23`-bit finite Gumbel: strictly finite extrema `[-2.811541, +16.635532]` across `[0, 0xFFFFFFFF]`.
- Relational `V_ring`: `Delta U_{L_k} * U_{tau_0} = U_{tau_1}` left-action closure max err `2.38e-7`; `S^3` tangent projection `<g_tan, Delta U>_4` orthogonality err `6.56e-7`.
- `torch.compile(fullgraph=True, backend="aot_eager")` over `H_256 x bent4` + `holosphere_s117::chunk32_fwd`: `0.0` max diff vs eager forward & backward!
- Real 2-step CPU forward+backward smoke across ALL 4 rows (`A16Int8ErrorFeedbackAdamW` updating `17` & `19` `A_16` tensors on Rows 2 & 3): finite losses decreasing cleanly on all 4 rows (`Row 3: 5.561497 -> 5.513412`).
