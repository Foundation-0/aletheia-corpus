# Track S157 (`EXP-Q40`): `HoloSphere-V4` Zero-HBM-Input & Zero-HBM-Output-Vocab End-to-End Showdown

- **Protocol ID:** `PREREG-S157` (`PREREG_S157.md`, pre-run SHA-256: `3dba2ba196c39ba6f0ed4a9f91a54d4ae70dde237f63350ee7321d0e3f2de4dd`)
- **Law-4 Verdict:** **`CONFIRMED`** (`G1_e2e_multicontext_quality = True`, `G2_fused_sm86_zero_spill_and_latency = True`)
- **Result Digest (`result_sha256`):** `43591c12d2dd778f3fea0c7b3e158ca51e00078a5b09d5434df816d9c8250a2c`
- **Verification Summary Digest (`summary_sha256`):** `5313da71b38a12427f488dbcb96ab35cf807bc20a2e3854ae7f48fcda529cef3`
- **PTXAS Zero-Spill Digest (`ptxas_receipt_sha256`):** `91116ecbd235a9808eb7f8a5ba0b7275fa5b37eb70564f6b972aa8e591c28a91`
- **Hardware & Compiler:** `NVIDIA GeForce RTX 3080 Laptop GPU` (`sm_86`), `nvcc` `Cuda compilation tools, release 13.4, V13.4.92` (`--Werror all-warnings`)
- **Telemetry Scope (`energy_power_status`):** `UNCONTROLLED_LAPTOP_NOT_CLAIMED` (zero uncontrolled mobile power/energy claims; exact silicon latency, parity, SEC heal, and multi-context UTF-8 BPB receipts only).

---

## 1. Executive Result

`Track S157` integrates our `16,896 B` (`16.5 KiB`) CTA-SMEM-resident 2-stage Monarch-`16x16` + `+512 B` FP16 byte-unigram bias ahead of `FWHT_256 x bent4` directly into the full multi-layer `HoloSphere` architecture — which already uses `0 B` HBM input embeddings via deterministic `H_256 x bent4` byte injection — creating **`HoloSphere-V4`: an end-to-end zero-HBM-input & zero-HBM-output-vocab language model (`0 B` HBM vocab tables total, `15.5x` smaller head than dense)**.

Both preregistered kill gates pass decisively:
1. **`G1_e2e_multicontext_quality = True` (`T = 512`, `T = 2048`, `T = 8192`):**
   - Across all three evaluation contexts (`65,536` held-out bytes per context, exact FP16 head evaluation, `3` seeds `{42, 137, 2026}`), **`V4_Monarch2BiasFWHT`** beats `V3_ScalarFWHT` by **`+1.6781` to `+1.6805 BPB`** (`>= 0.50` gate smashed by `3.3x`), beats exact matched-byte `16,896 B` `V3_LowRank16Bias` on **`3/3` seeds at all `3/3` contexts** by **`+0.8434` to `+0.8444 BPB`**, closes **`89.82%–89.91%`** of the entire `262 KiB` dense ceiling gap, and stays within **`0.1886 BPB`** (`T=2048`) and **`0.1902 BPB`** (`T=8192`) of `V3_DenseHead` (`<= 0.20` gate passed at BOTH long contexts with virtually zero extrapolation drift from `T=512` to `T=8192`).
2. **`G2_fused_sm86_zero_spill_and_latency = True` (Bare-Metal `sm_86` Fused E2E Megakernel):**
   - Fusing the full `16,896 B` 2-stage Monarch-`16x16` + byte-bias + `FWHT_256 x bent4` + Gumbel-23bit argmax head directly into the single-CTA `512`-thread `HoloSphere` `CellOp` megakernel (`s157_holosphere_v4_e2e_sm86.cu`) compiles under `nvcc --Werror all-warnings` with **`0` extra registers (`55` regs, identical to V3!), `0 B` stack/spills, `0` `LDL`/`STL`**, `26,292 B` SMEM (zero unions, zero `reinterpret_cast`), NaN-safe FP64 parity **`<= 5.23e-7`** (`< 1e-5`), bit-exact **`16/16` SEC heal (`0.0` hidden and logit error)**, and live RTX 3080 CUDA-Graph decode latency of **`5.7726 us/tok` (`173,232.2 tok/s`)** for 1-layer fused E2E (`4.3x` faster than the `<= 25.0 us/tok` / `>= 40,000 tok/s` gate) and **`10.4220 us/tok` (`95,950.9 tok/s`)** for 4-layer fused E2E — only **`+1.26 us/tok`** above `V3_ScalarFWHT`!

---

## 2. Controlled `CS-08` Iso-Budget 4-Arm x 3-Seed Multi-Context E2E Showdown

Shared trunk (`9,115,648` params, `0 B` HBM input vocab table): deterministic `H_256 x bent4` byte inject -> `CausalDepthwiseByteConv4` -> `4`-layer `HoloSphereBlock` (`d_model = 512`, `n_heads = 16`, `d_ff = 800`, long-context RoPE `base = 500,000`), trained `300` AdamW steps x `B = 2` x `T_train = 2048` (`1,228,800` tokens/seed) on `holosphere-v3-flagship-corpus`, evaluated on `65,536` held-out UTF-8 bytes at each context (`128 x 512`, `32 x 2048`, `8 x 8192`) under exact FP16 head weights.

### Mean Held-Out UTF-8 BPB Across Context Lengths (`T = 512`, `2048`, `8192`)

| Arm | Head Params | Head FP16 (B) | HBM Input / Output Table (B) | `T = 512` Mean BPB | `T = 2048` Mean BPB | `T = 8192` Mean BPB | Max FP16 Quant Diff |
|---|---:|---:|---:|---:|---:|---:|---:|
| `V3_ScalarFWHT` | `1` | `2` | `0 / 0` | `5.6967` | `5.6935` | `5.6957` | `0.011947` |
| `V3_LowRank16Bias` (`CS-08` matched-byte) | `8,448` | `16,896` | `0 / 16,896` | `4.8619` | `4.8569` | `4.8611` | `0.000673` |
| **`V4_Monarch2BiasFWHT` (`HoloSphere-V4`)** | **`8,448`** | **`16,896`** | **`0 / 0`** | **`4.0175`** | **`4.0130`** | **`4.0176`** | **`0.000316`** |
| `V3_DenseHead` (Dense ceiling) | `131,329` | `262,658` | `0 / 262,658` | `3.8290` | `3.8244` | `3.8274` | `0.000067` |

### Per-Seed & Gate Breakdown (`{42, 137, 2026}`)

| Context | `V4` Seeds (`42 / 137 / 2026`) | `LowRank16` Seeds | `Dense` Seeds | `V4` Lift vs `Scalar` (`>= 0.50`) | `V4` Lift vs `LowRank16` (`3/3`) | `V4 - Dense` (`<= 0.20` at `T>=2048`) | Dense Gap Closed |
|---|---|---|---|---:|---:|---:|---:|
| `T = 512` | `3.9692 / 4.0292 / 4.0541` | `4.7407 / 4.8779 / 4.9672` | `3.8214 / 3.8429 / 3.8227` | **`+1.6792`** (`3/3`) | **`+0.8444`** (`3/3`) | `+0.1885` | **`89.91%`** |
| `T = 2048` | `3.9632 / 4.0246 / 4.0512` | `4.7366 / 4.8736 / 4.9607` | `3.8173 / 3.8375 / 3.8184` | **`+1.6805`** (`3/3`) | **`+0.8440`** (`3/3`) | **`+0.1886`** (`PASS`) | **`89.91%`** |
| `T = 8192` | `3.9703 / 4.0278 / 4.0548` | `4.7394 / 4.8765 / 4.9673` | `3.8208 / 3.8399 / 3.8216` | **`+1.6781`** (`3/3`) | **`+0.8434`** (`3/3`) | **`+0.1902`** (`PASS`) | **`89.82%`** |

---

## 3. Fused Bare-Metal `sm_86` `HoloSphere-V4` E2E Megakernel (`ptxas` / SASS / Parity / Latency)

Compiled with `nvcc -O3 -std=c++17 -arch=sm_86 --ptxas-options=-v --Werror all-warnings --shared -Xcompiler -fPIC,-Wall,-Wextra,-Werror`:

| Kernel (`s157_holosphere_v4::*`) | Regs | Barriers | SMEM (B) | Stack / Spill (B) | `LDL` / `STL` | `ATOMG.E.CAS.STRONG.SYS` | `RED.E.OR.STRONG.SYS` | `ATOMS` (SMEM) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `holosphere_v3_e2e_scalar_fwht_sm86` | `55` | `1` | `14,004` | `0 / 0 / 0` | `0 / 0` | `1` | `1` | `3` |
| **`holosphere_v4_e2e_monarch2_bias_fwht_sm86`** | **`55` (`+0`)** | **`1`** | **`26,292`** | **`0 / 0 / 0`** | **`0 / 0`** | **`1`** | **`1`** | **`3`** |

### Live RTX 3080 (`GA104M`, `sm_86`) Fused E2E Measurements

| Configuration | NaN-Safe FP64 Max Err (`< 1e-5`) | `16/16` SEC Heal Err | Live CUDA-Graph Latency (`us/tok`) | Throughput (`tok/s`) | Marginal `V4 - V3` Delta |
|---|---:|---:|---:|---:|---:|
| `V3_ScalarFWHT` (`1L` fused CellOp + scalar head) | `2.7923e-6` | — | `4.5109` | `221,686.5` | baseline |
| **`V4_Monarch2BiasFWHT` (`1L` fused CellOp + Monarch-2 head)** | **`5.2342e-7`** | — | **`5.7726`** (`<= 25.0 PASS`) | **`173,232.2`** (`>= 40,000 PASS`) | **`+1.2617 us/tok`** |
| `V3_ScalarFWHT` (`4L` fused CellOp + scalar head) | — | — | `9.1640` | `109,122.7` | baseline |
| **`V4_Monarch2BiasFWHT` (`4L` fused CellOp + Monarch-2 head)** | **`4.2359e-7`** | **`0.0` hidden & logits (`packed=16`, `sys=1`)** | **`10.4220`** | **`95,950.9`** | **`+1.2580 us/tok`** |

- Clean step canary verification: `clean_packed_u32 = 0`, `clean_sys_atomics = 0` (`0` PCIe `.sys` transactions on clean steps).

---

## 4. Verification Receipts & Honest Scope Boundaries

- **Pure-`Q`/`Z` Verifier (`verify_s157_holosphere_v4_e2e.py --check --require-verdict CONFIRMED --json`):** `PASS`, `0` floats, `0` `ast.Div`, `0` `ast.Pow`, `0` bare `assert`s, strict `object_pairs_hook` duplicate-key refusal, raw-byte canonical JSON check, closed nested allowlists, `32`-fixture AST escape guard, `83/83` bad / `50/50` good energy-policy guard, exact pure-`Z` `H_256` involution + `FWHT_256 x bent4` Parseval (`2568 -> 657408`) + `16/256` vs `256/256` Monarch reachability + `[16,11,4]` `16/16` SEC oracle, and exact `Fraction` recomputation of every metric, throughput, gate, and verdict.
- **`3x -I` Parity (`-I -B`, `-I -O -B`, `-I -B -W error`):** Byte-identical CLI digest `6460bc7efdad557afd25d5cdef3bc8c83caf74453bc7f75f3bbcc1be1a3e0b54` x3; `test_s157_r5.py` `5/5 OK` x3.
- **Honest Scope:** The E2E PyTorch study uses `HoloSphereBlock` (hyperspherical SDPA + SwiGLU with `0 B` HBM `H_256 x bent4` byte injection, `9.1M` params, `300` steps at `T_train = 2048`), while the fused `sm_86` CUDA megakernel benchmarks the 16-warp `d_model = 512` `SU(2)`+INT8+KV `CellOp` fused directly with the exact FP16 `V4_Monarch2BiasFWHT` head; extending end-to-end training to full `15M+` fused `CellOp` weights and larger BPE vocabularies (`V = 4096..32768`) is the natural follow-on track.
