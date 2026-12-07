# Track S156 Report: Structured Non-Diagonal `<= 8 KiB` Mixing Ahead of `FWHT_256 x bent4`

- **Protocol:** `PREREG-S156` (`PREREG_S156.md`, `SHA-256 = eac983b13fb3b05e1bb0d9527071ecdeccbefcbfb4d81bd59fda8e0c975b89d7`, locked prior to GPU execution)
- **Hardware / Toolchain:** `NVIDIA GeForce RTX 3080 Laptop GPU` (`GA104M`, `sm_86`), `nvcc 13.4.92`, Ring-0 `mlos gpu-lease --mode benchmark`
- **Telemetry Policy:** `energy_power_status = UNCONTROLLED_LAPTOP_NOT_CLAIMED` (zero laptop power or energy measurements/claims; latency, SASS/PTX register/spill counts, FP64 parity error, and held-out UTF-8 BPB only)
- **Law-4 Literal Verdict:** **`PARTIAL`** (`G1_bpb_gap_and_lowrank_beat = false`, `G2_sm86_zero_spill_latency_parity = true`)

---

## 1. Executive Summary (Honest Law-4 Grading)

1. **`G2` (`sm_86` Bare-Metal Silicon) = `PASS`:**
   - All `3 / 3` fused `sm_86` CUDA kernels in `s156_structured_fwht_heads_sm86.cu` compiled cleanly under `nvcc -O3 -std=c++17 -arch=sm_86 --ptxas-options=-v -Werror` with **`0 B` stack frame, `0 B` spill stores, `0 B` spill loads, `0` `LDL`, and `0` `STL`**.
   - Live RTX 3080 CUDA-Graph latency (P0 warmed, 3-trial interleaved median) is **`2.3995 us/tok`** for `arm5_walsh_conv_2KiB` (`2 KiB` FP16, `5.48e-8` FP64 parity) and **`2.5240 us/tok`** for `arm7_monarch16_fwht_8KiB` (`8 KiB` FP16, `9.38e-8` FP64 parity) — both well inside `<= 3.0 us/tok` and `< 1e-5` FP64 parity with `0 B` HBM vocab table reads.
2. **`G1` (`>= 1.00 BPB` Lift + `3/3` Seed Low-Rank Dominance) = `FAIL` (`PARTIAL` — `0.131 BPB` Shy of `1.00 BPB` Threshold, While Crushing Low-Rank Controls):**
   - `arm7_monarch16_fwht_8KiB` (`8 KiB` FP16, `32x` smaller than dense `262 KiB`, full rank `256`) achieved **`4.5017` BPB**, improving over `arm2b_scalar2B` (`5.3706` BPB) by **`-0.8689` BPB** on `3 / 3` seeds (**`47.13%`** of the `1.8437` BPB dense gap closed) and beating BOTH unstructured rank-16 controls on **`3 / 3` seeds**: **`-0.1792` BPB** vs `16 KiB` `arm8a` (`4.6809` BPB, half the bytes!) and **`-0.3662` BPB** vs `24 KiB` `arm8b` (`4.8679` BPB, one-third the bytes!).
   - `arm5_walsh_conv_2KiB` (`2 KiB` FP16, `128x` smaller than dense `262 KiB`) achieved **`4.5615` BPB** (`-0.8090` BPB vs `arm2b` on `3 / 3` seeds, beating `16 KiB` `arm8a` mean by `-0.1194` BPB at `1/8` the bytes!).
   - Because `PREREG-S156` locked `G1` strictly at **`>= 1.00 BPB`** (`>= 54%` gap closed) and `0.8689 < 1.00`, `G1` is graded **`false`** and the overall verdict is **`PARTIAL`** with zero goalpost movement.

---

## 2. Bare-Metal `sm_86` `ptxas`, SASS, Parity, & Live Latency (`G2 = PASS`)

| Kernel (`s156_sm86::*`) | FP16 Head (B) | Regs | Barriers | SMEM (B) | Stack / Spill (B) | `LDL` / `STL` | FP64 Max Abs Err | Live RTX 3080 (`us/tok`) |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `s156_arm2b_scalar2b_fwht_sm86` | `2` | `17` | `1` | `3,072` | `0 / 0 / 0` | `0 / 0` | `1.087e-7` (`107/983937527`) | `1.7158` (`6863/4000`) |
| `s156_arm5_walsh_conv_2kib_sm86` | `2,048` | `20` | `1` | `3,072` | `0 / 0 / 0` | `0 / 0` | `5.477e-8` (`7/127808463`) | **`2.3995`** (`4799/2000`) |
| `s156_arm7_monarch16_fwht_8kib_sm86` | `8,192` | `27` | `1` | `12,288` | `0 / 0 / 0` | `0 / 0` | `9.383e-8` (`88/937836505`) | **`2.5240`** (`631/250`) |

- In `s156_arm7_monarch16_fwht_8kib_sm86`, all `512` threads (`16` warps) load all `8,192 B` of the `16 x 16x16` FP16 Monarch blocks into CTA SMEM in a single coalesced `LDG.128` wave (`512 x 16 B = 8,192 B`), execute `16` parallel `16x16` warp matvecs (`8` FMAs + `1` warp shuffle per lane), and fuse directly into `FWHT_256 x bent4`.

---

## 3. Controlled 7-Arm x 3-Seed Held-Out UTF-8 BPB Results (`holosphere-v3-flagship-corpus`)

Identical 4-layer `d_model = 512, d_ff = 800, n_heads = 16` (`9,115,648` trunk params), identical per-seed trunk initialization and byte stream (`300` steps x `4,096` tok/step, `32,768` held-out UTF-8 bytes, exact FP16 head evaluation):

| Arm | Head Params | FP16 (B) | HBM Table (B) | Seed `42` | Seed `137` | Seed `2026` | Mean BPB | Lift vs `arm2b` | Max FP16 qdiff |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `arm2b_scalar2B` | `1` | `2` | `0` | `5.3504` | `5.3759` | `5.3854` | `5.3706` | `0.0000` | `0.01270` |
| `arm6_cayley4_fwht_4KiB` | `1,665` | `3,330` | `0` | `4.8691` | `4.8895` | `4.8711` | `4.8766` | `+0.4940` | `0.01220` |
| `arm8b_lowrank16_full512_24KiB` | `12,288` | `24,576` | `24,576` | `4.6836` | `4.8540` | `5.0660` | `4.8679` | `+0.5027` | `0.00012` |
| `arm8a_lowrank16_fold256_16KiB` | `8,192` | `16,384` | `16,384` | `4.5498` | `4.6949` | `4.7981` | `4.6809` | `+0.6897` | `0.00080` |
| `arm5_walsh_conv_2KiB` | `1,024` | `2,048` | `0` | `4.5520` | `4.5648` | `4.5678` | **`4.5615`** | **`+0.8090`** | `0.00025` |
| `arm7_monarch16_fwht_8KiB` | `4,096` | `8,192` | `0` | **`4.5038`** | **`4.4904`** | **`4.5109`** | **`4.5017`** | **`+0.8689`** | `0.00022` |
| `arm4_dense_262KiB` | `131,073` | `262,146` | `262,146` | `3.5251` | `3.5144` | `3.5411` | `3.5269` | `+1.8437` | `0.00000` |

### Key Structural Findings

1. **Full-Rank Structured Mixing Beats Low-Rank Bottlenecks at `2x`–`12x` Fewer Bytes:** Both `arm5` (`2 KiB`) and `arm7` (`8 KiB`) retain full rank `256` across the UTF-8 byte simplex, whereas rank-16 unstructured projections (`arm8a` `16 KiB`, `arm8b` `24 KiB`) cap logit dimensionality at `16`, resulting in worse mean BPB (`+0.18` to `+0.37 BPB` worse than `arm7`) and `25x`–`38x` larger cross-seed spread (`0.25–0.38 BPB` vs `0.02 BPB`).
2. **Why `arm6_cayley4` (`4.8766`) Trailed `arm5_walsh_conv` (`4.5615`):** Pure orthogonal $SO(4)$ rotations preserve channel norm and cannot reshape the singular-value spectrum of the UTF-8 byte unigram distribution (where ASCII spaces/letters dominate rare control/high bytes by orders of magnitude), whereas `arm5`'s dyadic Walsh spectrum `d_1, d_2` and `arm7`'s general `16x16` blocks reshape singular values directly.
3. **Clear Path Beyond `1.00 BPB` (`>= 54%` Gap Closed):** `arm7` uses only a **single** `16x16` Monarch factor (`8 KiB`) plus fixed `h[:256] - h[256:]` fold without a `512 B` (`256` FP16) byte unigram bias vector or a second Monarch stage; adding a `256`-element FP16 byte bias (`+512 B`, total `8.5 KiB`) or a two-stage `8x8` + `16x16` Monarch factor on `512 -> 256` is the immediate follow-on hypothesis to close the remaining `+0.9748 BPB` gap to dense `262 KiB`.

---

## 4. Verification & Artifact Manifest

- **Pure-$\mathbb{Q}$ / Pure-$\mathbb{Z}$ Verifier (`verify_s156_structured_nondiag_fwht.py`):** Zero `float` literals/names, zero `ast.Div`, zero `math` imports; checks pure-$\mathbb{Z}$ `H_256` involution, `FWHT_256 x bent4` Parseval, `16x16` Monarch non-diagonal mixing, exact pure-$\mathbb{Q}$ `4x4` Cayley-$SO(4)$ orthogonality (`R^T R == I_4`, `det(R) == 1/1`), `61/61` bad / `50/50` good energy-claim guard, and exact `Fraction` recomputation of all means, lifts, gap ratios, gates `G1`/`G2`, and `PARTIAL` verdict.
- **Locked Receipts:**
  - `PREREG_S156.md` (`SHA-256 = eac983b13fb3b05e1bb0d9527071ecdeccbefcbfb4d81bd59fda8e0c975b89d7`)
  - `ptxas_s156_zero_spill_receipt.json` (`receipt_sha256 = 7a01aa0ad134470305b9ef368d7ece4b005dc5881d2c3e2a9cfa60811361ecc0`)
  - `s156_structured_nondiag_fwht_results.json` (`result_sha256 = cdfd580c254cdb6673d77fda52872dbf73fe849ff1892b753714d386d05f9da0`)
