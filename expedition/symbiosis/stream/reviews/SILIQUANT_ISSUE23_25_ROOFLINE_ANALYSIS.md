# Pure-$\mathbb{Z}/\mathbb{Q}$ Exact TPU v5e HBM & Arithmetic-Intensity Roofline Synthesis for `Moissanite-Labs/siliquant#23` & `#25`

- **Audit Date:** `2026-11-23`
- **Target Repository (`isPrivate=false`):** `Moissanite-Labs/siliquant` (Issues `#23` & `#25`, zero GitHub writes performed pending verifier clearance)
- **Oracle Class:** `exact` (pure Python 3 stdlib $\mathbb{Z}/\mathbb{Q}$, zero floats, zero bare `assert`s, full Zone-B strict I/O hardening)
- **Honest Part-E vs. Part-I Scope:** `measured_kernel_tok_s_present: false`, `measured_tco_present: false`. All throughput, ridge-point, VMEM, op-count, and parameterized list-price figures below are **Part-E architectural ceilings & falsifiers**, NOT measured Pallas/TPU tok/s or real serving TCO.
- **Executable Verifier & Certificate Anchor:**
  - Verifier script: `siliquant_issue23_25_roofline_verifier.py` (`--standalone --json` canonical SHA-256: `50de378116994f770aa5d10c1df598fffbd4022482e3c3fe1b77274e5b501721`)
  - `payload_sha256`: `ba23bacf218714b78e829754ddc32a07ea0f9516e40e7c0f90fbb779506ffb48`
  - `certificate_sha256`: `4569b496f9dc0813c2d469406970c07ada41fe73965631962aae2131ca38ef50`
  - R5 verification suite: `test_siliquant_issue23_25_roofline_r5.py` (`4`-mode `-I` parity, `44/44` live `aletheia v2.0.0 mutate`, `6/6` exhaustive AST `BoolOp`, `23/23` CLI + `18/18` in-memory `S19c` Zone-B fuzzer)

---

## 1. Non-Duplication & Delta Over Prior Comments on `#23` & `#25`

Existing comments on `#23` and `#25` already cover:
- `@mithrax-exo` (`#23` `12:48Z`, `#25` `16:52Z`, `02:21Z`): `PZ32:b136s8` (`4.505` bpw) vs `Q4_K_M` (`4.80–4.82` bpw, `6.2–6.6%` byte saving), the `min(bandwidth_ceiling, decode_ceiling)` CPU falsifier, and `PR #41` Step-1 real-weight KL (`HBG128:b560s16` beats `Q4_K_M` by `18.2 / 17.1 / 8.9` errors on Qwen2.5 / SmolLM2 / Llama-3.2, while Voronoi `VH8Z32` trails `Q4_K_M` and `3.0`-bit `HBG128:b368s16` loses to `ZBG` on SmolLM2).
- `AUDIT-103R2`, `AUDIT-112R` (`#35`), `AUDIT-115R` (`#36`), `AUDIT-116R`: weight-only $B=1$ HBM ceilings, `E_8^4` zero-division C11 codec, AVX2 cycle breakdown (`68–75%` Stage 1), and `guide_a` `O(1)` bucket guide (`38.2 / 92.8 M w/s/c` on Zen 1 CPU).

**What this synthesis adds (exact pure-$\mathbb{Z}/\mathbb{Q}$, integrating all four newly verified pillars):**
1. **True Three-Way TPU v5e Roofline & Batch Ridge Transition (`B = 1..128`):** Adds MXU BF16 compute ceilings (`197 TFLOP/s`), exact ridge batch $B^*(r)$, exact decoder break-even rate $R_{\mathrm{decode}}$ (`ns/w` metric requested in `#23`), and exact parameterized `$/1M tokens` derivation.
2. **Exact Integration of `AUDIT-112R`/`116R` (VMEM & `u32`/`u64` ALU Fit), `AUDIT-119BR` (`#42`, `Block-H2 == WHT_8` `3x` Cut), `AUDIT-121AR` (`#44`, `0`-Extra-Bit Conformal Wings), and `AUDIT-121F` (`S21f`, `21.22x`/`15.92x` Zero-Unpack Stage-2 Norm Check).**
3. **Executable Pre-Registered Falsifiers (`F1..F4`)** ready for `#23`'s `experiments/` serving plan before any TPU/Pallas run.

---

## 2. Pillar 1 & 2: Exact TPU v5e Ridge Points, Batch Saturation & Parameterized List-Price Cost

Published single-chip Google Cloud TPU v5e architectural constants (exact integers/rationals):
- HBM2e bandwidth: $B_{\mathrm{HBM}} = 819{,}000{,}000{,}000\text{ B/s}$ (`819 GB/s`)
- BF16 MXU peak: $P_{\mathrm{BF16}} = 197{,}000{,}000{,}000{,}000\text{ FLOP/s}$ (`197 TFLOP/s`) $\Rightarrow$ exact BF16 ridge point $I_{\mathrm{ridge}}^{\mathrm{BF16}} = \mathbf{197000/819 \approx 240.537\text{ FLOP/B}}$
- INT8 MXU peak: $P_{\mathrm{INT8}} = 394{,}000{,}000{,}000{,}000\text{ OP/s}$ (`394 TOP/s`) $\Rightarrow$ exact INT8 ridge point $\mathbf{394000/819 \approx 481.074\text{ OP/B}}$
- On-chip VMEM SRAM: $128\text{ MiB} = 134{,}217{,}728\text{ B}$; HBM2e capacity: $16\text{ GiB} = 17{,}179{,}869{,}184\text{ B}$
- Parameterized cost anchor: $\text{USD}/10^6\text{ tok} = \frac{C_{\mathrm{hr}} \cdot 10^6}{3600 \cdot \text{TPS}} = \frac{2500\, C_{\mathrm{hr}}}{9\, \text{TPS}}$, evaluated below at Google Cloud's published on-demand anchor $C_{\mathrm{hr}} = 6/5 = \$1.20/\text{chip-hr}$ (scales linearly for any 1-yr/3-yr CUD rate).

### 2.1 Exact Per-Format TPU v5e Architectural Bounds

| Format / Arm | Exact `bpw` ($\mathbb{Q}$) | HBM Ceiling vs. `Q4_K_M` ($\mathbb{Q}$) | HBM IO Cut vs. `FP16` | HBM Weight Stream (`G w/s`) | BF16 Ridge Batch $B^*(r)$ ($\mathbb{Q}$ / dec) | $B=1$ MXU Util. |
|---|---:|---:|---:|---:|---:|---:|
| `FP16` | `16` | `3/10` (`0.300000×`) | `0.0000%` | `409.500` | `197000/819` (`240.537`) | `0.4157%` |
| `Q4_K_M` (`4.80`) | `24/5` | `1` (`1.000000×`) | `70.0000%` | `1,365.000` | `19700/273` (`72.161`) | `1.3858%` |
| `PZ32:b136s8+K10` (`#12`) | `901/200` | `960/901` (`1.065483×`) | `71.8438%` | `1,454.384` | `887485/13104` (`67.726`) | `1.4765%` |
| **`EBG32:b136s8` / `HBG` (`4.50`)** | **`9/2`** | **`16/15` (`1.066667×`)** | **`71.8750%`** | **`1,456.000`** | **`24625/364` (`67.651`)** | **`1.4782%`** |
| `E8_Had` (`#24` exact `4.46875`) | `143/32` | `768/715` (`1.074126×`) | `72.0703%` | `1,466.182` | `270875/4032` (`67.181`) | `1.4885%` |
| `INT4` (floor ref.) | `4` | `6/5` (`1.200000×`) | `75.0000%` | `1,638.000` | `49250/819` (`60.134`) | `1.6629%` |
| **`EBG32:b88s8` / `HBG` (`3.00`)** | **`3`** | **`8/5` (`1.600000×`)** | **`81.2500%`** | **`2,184.000`** | **`24625/546` (`45.101`)** | **`2.2173%`** |

### 2.2 Multi-Model `B = 1` Ceilings & Batch Saturation Sweep (Weights-Only, Single TPU v5e)

*(Model parameter counts match `AUDIT-103R2`: `Llama-3.2-1B` `1,235,814,400`, `Qwen2.5-1.5B` `1,543,714,304`, `SmolLM2-1.7B` `1,711,376,384`, and `Gemma-4-E4B` nominal `4,000,000,000` active-weight placeholder — NOT the `7.5B` full GGUF sum; full-model figures scale strictly by `N_actual / 4e9`.)*

| Model (`N` params) | `Q4_K_M` (`4.80`) `B=1` tok/s / HBM% / Ref `$/1M` | `EBG32:b136s8` (`4.50`) `B=1` tok/s / HBM% / Ref `$/1M` | `EBG32:b88s8` (`3.00`) `B=1` tok/s / HBM% / Ref `$/1M` | MXU Compute Cap (All Formats, `B >= 73`) |
|---|---:|---:|---:|---:|
| `Llama-3.2-1B` (`1.236B`) | `1,104.535` / `4.316%` / `$0.301786` | **`1,178.170`** / `4.046%` / `$0.282925` | **`1,767.256`** / `2.698%` / `$0.188616` | `79,704.525` tok/s |
| `Qwen2.5-1.5B` (`1.544B`) | `884.231` / `5.391%` / `$0.376975` | **`943.180`** / `5.054%` / `$0.353414` | **`1,414.770`** / `3.370%` / `$0.235610` | `63,807.143` tok/s |
| `SmolLM2-1.7B` (`1.711B`) | `797.604` / `5.977%` / `$0.417919` | **`850.777`** / `5.603%` / `$0.391799` | **`1,276.166`** / `3.736%` / `$0.261199` | `57,556.012` tok/s |
| `Gemma-4-E4B` (`4.0B` nom.) | `341.250` / `13.970%` / `$0.976801` | **`364.000`** / `13.097%` / `$0.915751` | **`546.000`** / `8.731%` / `$0.610501` | `24,625.000` tok/s |

**Batch-Size Saturation Wall (`Gemma-4-E4B` `4.0B` nom., single TPU v5e, assuming HBM-saturating decoder):**
- At **`B = 1..64`**: HBM-bound (`EBG32:b136s8` leads `Q4_K_M` by exact `16/15 = +6.67%`: `23,296` vs `21,840` tok/s at `B = 64`).
- At **`B = 68`**: `EBG32:b136s8` hits the MXU wall (`24,625.000` tok/s, `$0.013536/1M`) while `Q4_K_M` is still HBM-bound (`23,205.000` tok/s, `$0.014365/1M`, gap shrinks to `+6.12%`).
- At **`B >= 73`** (`B > 19700/273`): **ALL formats hit the identical `24,625.000` tok/s MXU compute ceiling (`0.00%` throughput gain over `Q4_K_M`)**; only HBM footprint / KV-cache headroom (`13.097%` vs `13.970%`, or `8.731%` at `88b`) and output KL quality remain!
- For **`EBG32:b88s8` (`3.00` bpw)**: `+60.00%` (`8/5×`) throughput gain holds across `B = 1..45` (`17,472` vs `10,920` tok/s at `B = 32`), hitting MXU saturation early at **`B = 46`** (`> 24625/546 = 45.101`).

---

## 3. Integrating All `4` Certified Architectural Upgrades into TPU v5e Hardware Constraints

### 3.1 `AUDIT-112R` (`#35`) + `AUDIT-116R`: On-Chip VMEM Residency & Native `u32` vs. `u64` ALU Split
- **Exact Table Collapse & `128 MiB` TPU v5e VMEM Footprint:**
  - `AUDIT-112R` shrinks raw `BallIndex` `E_8` DP tables by **`1864884/9475` (`196.82×`)** at `136b` (`11,189,304 -> 56,850 B` = **`0.04236%`** of `128 MiB` VMEM) and **`45892/183` (`250.78×`)** at `88b` (`1,376,760 -> 5,490 B` = **`0.00409%`** of VMEM), with **`0`** hardware `div`/`idiv` instructions.
  - Adding `AUDIT-116R`'s `O(1)` `guide_a` bucket tables (`b = rem >> sh`, zero bitstream change) uses **`1,603,328 B` (`1.19457%` of `128 MiB` VMEM)** at `136b` and **`93,472 B` (`0.06964%` of VMEM)** at `88b` — leaving **`> 98.8%`** of VMEM free for activations/weight tiles (contrasting falsified `136b` `d8_pshufb` at `19,411,080 B` = `14.46238%` of VMEM).
- **Honest TPU v5e VPU Bit-Width Split (Law 4):**
  - `EBG32:b88s8` (`m_max = 48`, $W_1 = 360{,}605{,}761$, **`29` bits**) fits natively in TPU v5e's 32-bit VPU integer lanes (`uint32`).
  - `EBG32:b136s8` (`m_max = 391`, $W_1 = 1{,}525{,}056{,}448{,}801$, **`41` bits**) exceeds 32 bits and requires 2-limb emulated `uint64` arithmetic in Stage 1 on a 32-bit VPU.
- **CPU Falsifier Confirmed:** Even with `guide_a`, scalar Zen-1 CPU (`38.2 M w/s/c` = `26.178 ns/w` on `136b`, `92.8 M w/s/c` on `88b`) remains **`24720/191 = 129.42×`** slower than matched `4.50`-bpw Q4 (`4,944 M w/s`) and **`225000/191 = 1,178.01×`** slower than `llama.cpp` `Q4_K_M` (`45,000 M w/s/c`), confirming `#23`'s CPU falsifier.

### 3.2 `AUDIT-119BR` (`PR #42`): `Block-H2 == WHT_8` Exact `3x` Transform Cut
- Because $U_{\mathrm{BH2}}^{-1} U_{\mathrm{WHT8}} = \frac{1}{2}(H_4 \otimes I_2) \in W(E_8)$ preserves all `240/240` roots, replacing 3-stage `WHT_8` (`24` add/subs per 8-block = `3` ops/w, `96` per 32-weight super-block) with 1-stage pairwise `Block-H2` `(I_4 \otimes H_2)/\sqrt{2}` (`8` add/subs per 8-block = **`1` op/w**, `32` per super-block) gives an exact **`3×`** transform reduction with zero cross-lane shuffles beyond adjacent pairs and **`0` lattice/quality change**.
- On `4096 × 1024` activation-adjoint GEMV, pre-rotation drops from `3/4096` to **`1/4096` ops/weight**. On scalar CPU today, `AUDIT-115R`'s `1.65%–3.16%` WHT cycle share caps end-to-end Amdahl gain at **`1000/989 = 1.01112×`** to **`3750/3671 = 1.02152×`** (`+1.1%` to `+2.2%`); its full `2` ops/weight saving takes effect once Stage-1 unranking is vectorized on Pallas/GPU.

### 3.3 `AUDIT-121AR` (`PR #44`): Zero-Extra-Bit Graded Conformal Wings
- Recomputing the exact Eisenstein $E_4$ theta series $r_{E_8}(m) = 240\sigma_3(m)$ confirms complete-shell $E_8^{\mathrm{Had}}$ balls leave **`729,007`** unused slots at `3.0 bpw` ($2^{23} - 7{,}659{,}601$, $m \le 18$) and **`180,292,927`** unused slots at `4.5 bpw` ($2^{35} - 34{,}179{,}445{,}441$, $m \le 151$).
- Packing **`59,520`** graded conformal wing points (`11,520` inner cavity + `48,000` outer $\rho=9/8$ shells) consumes **`59520/729007 = 8.1645%`** (`3.0 bpw`) and **`59520/180292927 = 0.03301%`** (`4.5 bpw`) of unused slack: **`0` extra per-block bits (`0` HBM bytes added)**, eliminating `+K10`'s sparse FP16 column gathers (`4.505 -> 4.500` saves exact **`1/901 = 0.1110%`** bytes).
- **Honest Law-2b/4 Boundary:** Graded wings solve inner-cavity & heavy-tail radial walls, NOT interior bulk extended-Hamming parity (`E5` `9801/20000` persists vs $\mathbb{Z}^8$'s `1/20000`), and have not yet been wired into live model-output KL runs (`PR #41` showed unwinged `3.0`-bit `HBG128` still trails `ZBG` on SmolLM2).

### 3.4 `AUDIT-121F` (`Track S21f`): Zero-Unpack Stage-2 Norm Verification Overhead
- Tier-1 shell-index verification certifies exact packed $\|w_b\|_2^2 = 2 s_b^2 m_b$ with **`0` coordinate unranks**, **`0` `WHT_8`/`Block-H2` butterflies**, and **`0` runtime per-token HBM bytes**, cutting one-time load/verification ops per 32-weight super-block by exact **`191/9 = 21.2222×`** (`9` vs `191` ops on `88b`) and **`191/12 = 15.9167×`** (`12` vs `191` ops on `136b`):
  - `Llama-3.2-1B` (`38,619,200` super-blocks): `7.376B` -> **`347.6M`** (`88b`) / **`463.4M`** (`136b`) ops
  - `Qwen2.5-1.5B` (`48,241,072` super-blocks): `9.214B` -> **`434.2M`** (`88b`) / **`578.9M`** (`136b`) ops
  - `SmolLM2-1.7B` (`53,480,512` super-blocks): `10.215B` -> **`481.3M`** (`88b`) / **`641.8M`** (`136b`) ops
  - `Gemma-4-E4B` (`125,000,000` nom. super-blocks): `23.875B` -> **`1.125B`** (`88b`) / **`1.500B`** (`136b`) ops

---

## 4. Exact Pre-Registered Falsifiers (`F1..F4`) for `#23` & `#25` Step 2–3

For any candidate packed arm at exact rate $r$ bpw vs. `Q4_K_M` (`4.80` bpw) with measured chip-wide weight-decode throughput $R_{\mathrm{decode}}$ (weights/sec) and batch size $B$:

$$\text{TPS}(B, r) = \min\!\left(\frac{8 B \cdot B_{\mathrm{HBM}}}{N \cdot r},\;\; \frac{B \cdot R_{\mathrm{decode}}}{N},\;\; \frac{P_{\mathrm{BF16}}}{2 N}\right)$$

1. **`F1` (CPU Decode Falsifier — ALREADY TRIGGERED):** Scalar CPU `EBG32:b136s8` (`38.2 M w/s/c`, `26.178 ns/w`) fails to beat `Q4_K_M` by `129×–1,178×`.
2. **`F2` (TPU v5e Pallas Decoder Break-Even Falsifier):** `EBG32:b136s8` (`4.50` bpw) fails to beat `Q4_K_M` (`4.80` bpw) on TPU v5e if measured chip-wide Pallas decode rate $R_{\mathrm{decode}} \le \mathbf{1{,}365 \times 10^9\text{ w/s}}$ (`0.7326 ps/w` chip-wide), and fails to saturate `819 GB/s` HBM below **`1,456 G w/s`** (`0.6868 ps/w`). For `88b` (`3.00` bpw), full HBM saturation requires **`2,184 G w/s`** (`0.4579 ps/w`), though any $R_{\mathrm{decode}} > 1{,}365\text{ G w/s}$ already beats `Q4_K_M` in the bandwidth-bound regime.
3. **`F3` (MXU Compute-Bound Batch Wall Falsifier):** For batch size $B \ge 73$ (`> 19700/273`), TPU v5e is BF16 MXU compute-bound (`197 TFLOP/s`), so `4.50` bpw delivers **`0.00%`** throughput gain over `Q4_K_M` regardless of decoder speed (value shifts purely to KL quality & HBM/KV-cache headroom).
4. **`F4` (`3.00`-Bit Quality Gate Falsifier):** Because `PR #41` showed unwinged `3.0`-bit `HBG128:b368s16` (`0.6299`) trails `ZBG` (`0.4196`) on SmolLM2, deploying `88b`'s `+60.0%` HBM ceiling and native `uint32` VPU advantage requires real-weight KL verification of `AUDIT-121AR`'s zero-extra-bit graded conformal wings first.

---

## 5. Ready-to-Post Concise Summary Comment for `Moissanite-Labs/siliquant#23` & `#25`

> **Exact Pure-$\mathbb{Z}/\mathbb{Q}$ TPU v5e Three-Way Roofline & Falsifier Synthesis (Unifying `#35`, `#36`, `#41`, `#42`, `#44`, and Stage-2 Zero-Unpack Verification)**
>
> Building directly on `@mithrax-exo`'s `min(bandwidth_ceiling, decode_ceiling)` framing in `#23` and `PR #41`'s Step-1 real-weight results in `#25`, here are the exact rational TPU v5e (`819 GB/s` HBM, `197 TFLOP/s` BF16 MXU, `128 MiB` VMEM) bounds and pre-registered falsifiers (strictly Part-E architectural ceilings: `measured_kernel_tok_s_present: false`, `measured_tco_present: false`):
>
> 1. **Exact Three-Way Ceiling & Batch Ridge Wall:**
>    - TPU v5e's BF16 ridge point is exact `197000/819` (`240.537 FLOP/B`). That sets exact batch compute transitions at **`B* = 67.65`** (`24625/364`) for `4.50` bpw (`EBG32:b136s8` / `HBG`), **`B* = 72.16`** (`19700/273`) for `Q4_K_M` (`4.80` bpw), and **`B* = 45.10`** (`24625/546`) for `3.00` bpw (`EBG32:b88s8`).
>    - For **`B = 1..64`** (latency decode, where `B=1` MXU utilization is only `1.48%`), HBM saturation streams **`1,456 G w/s`** (`4.50` bpw, exact `16/15 = +6.67%` over `Q4_K_M`'s `1,365 G w/s`) and **`2,184 G w/s`** (`3.00` bpw, exact `8/5 = +60.00%`). On `Qwen2.5-1.5B` (`1.544B` params), `B=1` HBM ceilings are `884.2` (`Q4_K_M`) vs **`943.2`** (`4.50b`) vs **`1,414.8`** (`3.00b`) tok/s (and on a nominal `4.0B`-active budget: `341.25` vs `364.00` vs `546.00` tok/s; full `7.5B` weights scale linearly).
>    - Once **`B >= 73`**, ALL formats hit the identical `197 TFLOP/s` MXU cap (`0.00%` throughput gain over `Q4_K_M`), leaving only KL quality (`PR #41`'s `18.2 / 17.1 / 8.9`-error wins) and HBM/KV-cache headroom.
> 2. **How the Four Certified Architectural Pieces Fit Together on TPU v5e:**
>    - **VMEM & ALU Width (`#35` + `AUDIT-116R`):** Compact `E_8^4` zero-division tables take **`56.9 KB` (`0.042%` of `128 MiB` VMEM)** at `136b` and **`5.49 KB` (`0.004%`)** at `88b`; with `O(1)` `guide_a` bucket tables, total VMEM is **`1.60 MB` (`1.19%`)** at `136b` and **`93.5 KB` (`0.070%`)** at `88b` (`> 98.8%` VMEM free). Crucial hardware caveat: `88b` (`29`-bit $W_1$) fits natively in TPU v5e's 32-bit VPU (`uint32`), whereas `136b` (`41`-bit $W_1$) needs 2-limb emulated `uint64`.
>    - **`Block-H2 == WHT_8` (`PR #42`):** Replaces 3-stage `WHT_8` (`24` add/subs = `3` ops/w) with 1-stage pairwise `(I_4 \otimes H_2)/\sqrt{2}` (`8` add/subs = **`1` op/w**, exact **`3×`** cut, `1/4096` ops/w in adjoint GEMV) with `0` lattice change (Amdahl CPU gain is only `+1.1%..+2.2%` while Stage 1 dominates, so its payoff lands once Pallas vectorizes Stage 1).
>    - **Zero-Extra-Bit Conformal Wings (`PR #44`):** `59,520` inner/outer radial wing points fit strictly inside complete-shell theta-series slack (`8.16%` of `729,007` unused slots at `3.0b`; `0.033%` of `180.3M` slots at `4.5b`) -> **`0` extra HBM bytes**, removing `+K10`'s `4.505 -> 4.500` (`1/901`) sparse-column overhead (while honestly preserving the Law-2b bulk parity wall `E5` and still requiring live KL validation before `3.0`-bit serving).
>    - **Zero-Unpack Stage-2 Norm Verification (`AUDIT-121F`):** Certifying packed `E_8^4` Frobenius bounds directly from shell indices cuts verification ops **`21.22×`** (`191/9` on `88b`) and **`15.92×`** (`191/12` on `136b`) with `0` coordinate unranks, `0` butterflies, and `0` runtime HBM bytes.
> 3. **Exact Pre-Registered Falsifiers for Any TPU v5e / Pallas Plan Under `experiments/`:**
>    - **CPU (`F1`):** Already falsified (`38.2 M w/s/c` `guide_a` = `26.2 ns/w`, `129×–1,178×` slower than Q4 on CPU).
>    - **TPU v5e Decoder Floor (`F2`):** `4.50` bpw fails to beat `Q4_K_M` if measured chip-wide Pallas decode rate $R_{\mathrm{decode}} \le \mathbf{1{,}365\text{ G w/s}}$ (`0.7326 ps/w` chip-wide), and saturates HBM only at $R_{\mathrm{decode}} \ge \mathbf{1{,}456\text{ G w/s}}$ (`2,184 G w/s` for `3.00` bpw).
>    - **Batch Compute Wall (`F3`):** At $B \ge 73$, bandwidth savings vanish completely (`0.00%` tok/s gain over `Q4_K_M`).
>    - **Parameterized Cost Derivation:** $\text{USD}/10^6\text{ tok} = \frac{2500\,C_{\mathrm{hr}}}{9\,\text{TPS}}$ (e.g., at a `$1.20/chip-hr` public on-demand anchor, `Qwen2.5-1.5B` `B=1` ceiling is `$0.377` vs `$0.353` vs `$0.236` per `1M` tokens — strictly a formulaic ceiling until Pallas kernels measure real TPS).

---

## 6. Exact Verification Receipts

```bash
cd /path/to/reviews
python3 -I -B siliquant_issue23_25_roofline_verifier.py --standalone --json | sha256sum
# 50de378116994f770aa5d10c1df598fffbd4022482e3c3fe1b77274e5b501721
python3 -I -O -B -W error test_siliquant_issue23_25_roofline_r5.py -v
```
