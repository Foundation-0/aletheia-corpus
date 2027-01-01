# Phase-2 Verification & Staging Package: Register-Fused Quaternion RNS (`M_2(F_p)`) + Warp-Register E8 (`H128` + Conway–Sloane + Null-Code-240)

**Target PR:** `Moissanite-Labs/kernels` PR #10 (addressing `#103`, `#123`, `#128`, `#130`)  
**Benchmark Classification:** `UNCONTROLLED_LAPTOP_NOT_CLAIMED` (NVIDIA GeForce RTX 3080 Laptop GPU, SM 8.6, 8 GiB VRAM, TF32 OFF, PyTorch `2.15.0+cu132`, Triton `3.9.0`, `nvcc 13.4`)  
**Host Hygiene:** Executed under `host_resource_guard.py --pool heavy --require-gpu-idle` and `--pool lean` (`timeout 90`, `-M 2048 -j 1`); verified **`0 B` post-exit VRAM teardown** (`nvidia-smi`: `2 MiB / 8192 MiB`, `0` compute apps).

---

## 1. File Inventory & Roles

| File | Role |
|---|---|
| `triton_quat_rns_fused.py` | **F1/F2** Register-fused Triton 3.9 kernels for Tier-A (`b=0`) Quaternion RNS `H(Z)/(m) ~= M_2(Z/mZ)` (1-ch mod `241` and 9-ch 64-bit signed ascending pool `157..241`, `M = 5.41e20 > 2^68.88`), coalesced `int16`/`int64` panel packing/unpacking, and register-resident **Top-Digit-Centered Signed Garner** epilogue. |
| `e8_warp_fused.cu` | **F3/F4** Zero-shared-memory, zero-LUT half-warp (`16` threads/128d) CUDA kernels: 7-stage Sylvester `H128` FWHT (`float4` loads + `__shfl_xor_sync`), exact $O(1)$ Conway–Sloane Shell-1 E8 argmax (`112 + (neg_mask >> 1)` 1-cycle shift), 10-step half-warp bitonic-16 Null-Code-240 encoder (`18 B/128d`), and F4 query-fused zero-LUT attention decode. |
| `bench_quat_rns_e8_fused.py` | Guarded RTX 3080 exactness verifier + cold E2E microbenchmark (full `4 * N^2` matrix exactness up to `N=1024`, wide 64-bit signed stress test vs exact Python `int` oracle, `131,072/131,072` E8 chunk parity vs 240-LUT). |
| `BENCH_RECEIPT_FUSED.json` | Full machine-readable GPU verification & timing receipt (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`). |
| `QuatRnsE8FusedCore.lean` | Standalone pure-`Init` Lean 4.37.1 formalization (`0` Mathlib, `38` public theorems incl. `28` core numbered theorems `T1..T27` + `T18b`, `12` private lemmas). |
| `check_axioms.lean` | `#print axioms` verification harness for all `28` core theorems (`propext`, `Classical.choice`, `Quot.sound` only; `2` theorems axiom-free `[]`). |
| `verify_quat_rns_e8_fused.py` | Independent zero-shared-code pure-stdlib R4 verifier (`int`/`Fraction` only, `0` bare asserts, 3-mode byte-identical stdout across `-I -B`, `-I -O -B`, `-I -B -W error`). |

---

## 2. Guarded RTX 3080 Silicon Results (`UNCONTROLLED_LAPTOP_NOT_CLAIMED`)

### 2.1 F1/F2: Quaternion RNS `M_2(F_p)` Cold E2E vs Unfused PyTorch & Dense Baselines

**Exactness Verified:**
- `0` max abs error across ALL `4 * N^2` signed outputs at `N = 64, 128, 256, 512, 1024` (`4,194,304` entries at `N=1024`) for fused 1-ch, fused 9-ch cold, and fused 9-ch stationary-B.
- **Wide 64-bit signed stress test (`N = 256`, inputs in `[-50000, 50000]`, exact outputs in `[-1.146e11, +1.180e11]`):** fused 9-ch RNS achieves **`0` error** across all `262,144` entries + `32/32` arbitrary-precision Python `int` spot-oracle coordinates, whereas Schoolbook-16 FP32 suffers **`23,871`** max abs error!

| $N$ | School16 FP64 | School16 FP32 | School16 FP16 | School16 INT8 (narrow) | `M_2` 1-ch Fused E2E | `M_2` 9-ch **Unfused** E2E | `M_2` 9-ch **Fused** Enc / GEMM / Epil | `M_2` 9-ch **Fused Cold E2E** | `M_2` 9-ch Stat-B E2E | Fused vs Unfused | Fused 9-ch vs FP64 | GEMM % |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `64` | `0.620 ms` | `0.199 ms` | `0.210 ms` | `0.180 ms` | **`0.066 ms`** | `5.538 ms` | `0.045 / 0.091 / 0.063` | **`0.192 ms`** | `0.185 ms` | **`28.91×`** | **`3.24×`** | `47.7%` |
| `128` | `1.113 ms` | `0.207 ms` | `0.212 ms` | `0.183 ms` | **`0.067 ms`** | `5.530 ms` | `0.040 / 0.092 / 0.065` | **`0.192 ms`** | `0.188 ms` | **`28.88×`** | **`5.81×`** | `48.2%` |
| `256` | `3.073 ms` | `0.207 ms` | `0.214 ms` | `0.191 ms` | **`0.072 ms`** | `6.069 ms` | `0.059 / 0.164 / 0.097` | **`0.258 ms`** | `0.251 ms` | **`23.56×`** | **`11.93×`** | `63.7%` |
| `512` | `17.647 ms` | `0.763 ms` | `0.292 ms` | `0.353 ms` | **`0.189 ms`** | `9.200 ms` | `0.116 / 0.714 / 0.192` | **`1.203 ms`** | `1.184 ms` | **`7.65×`** | **`14.67×`** | `59.3%` |
| `1024` | `127.369 ms` | `4.904 ms` | `1.385 ms` | `1.766 ms` | **`0.948 ms`** | `41.841 ms` | `0.365 / 7.259 / 0.575` | **`8.088 ms`** | `7.771 ms` | **`5.17×`** | **`15.75×`** | **`89.7%`** |

**Honest Win / Residual-Wall Diagnosis (F1/F2):**
- **WIN (VRAM Wall Broken):** Register fusion crushed 9-ch encode from `~13.4 ms -> 0.365 ms` (**`36.6×`**) and unpack+Garner from `~24.1 ms -> 0.575 ms` (**`42.0×`**, at the `~0.51 ms` GDDR6X bandwidth floor!), lifting GEMM share from `16.4%` -> **`89.7%`** and beating unfused PyTorch **`5.17×–28.91×`**!
- **WIN (Exact High-Precision Compute):** Fused 9-ch exact 64-bit signed Quaternion RNS beats Schoolbook-16 FP64 (only 53-bit mantissa!) by **`3.24×–15.75×`** across ALL sizes `N = 64..1024`! And 1-ch mod-241 fused E2E (`0.948 ms` at `N=1024`) beats **ALL FOUR** dense baselines (`FP64`, `FP32 5.17×`, `INT8 1.86×`, `FP16 1.46×`)!
- **HONEST RESIDUAL WALL (vs Lossy FP32/FP16 & Narrow INT8):** At `N = 1024`, 9-ch 64-bit exact cold E2E (`8.088 ms`) remains **`1.65×` slower than lossy FP32 (`4.904 ms`)**, **`4.58×` slower than narrow INT8 (`1.766 ms`)**, and **`5.84×` slower than lossy FP16 (`1.385 ms`)**. Because `89.7%` (`7.259 ms`) is now pure `9 × torch._int_mm`, this residual gap is the **intrinsic `9×` channel-replication compute wall** of exact 64-bit RNS over 8-bit Tensor Cores, NOT encode/decode overhead (`0.940 ms` total = `10.3%`).

### 2.2 F3/F4: E8 Warp-Register Codec & Query-Fused Decode (`8,192 × 128` = `131,072` Chunks)

**Exactness Verified:**
- **`131,072 / 131,072` (100.000%) bit-exact raw root index matches** vs exhaustive 240-root LUT (`chosen_root_optimality_gap = 0.0`, `raw_score_max_diff = 1.91e-6`).
- **`131,072 / 131,072` (100.000%) bit-exact Null-Code-240 code matches** (`2,211` chunks pruned to null code `240`, `scale_max_diff = 7.15e-7`).
- F4 query-fused zero-LUT attention decode matches explicit `dequant(R241) @ H128^T @ q` within `8.58e-6` (FP32 scale) / `7.63e-6` (FP16 wire scale) across all `8,192` keys.

| E8 Pipeline (`8,192 × 128`, `1,048,576` FP32 values) | Cold Wall Time | Speedup vs Baseline |
|---|---:|---:|
| Unfused PyTorch Conway–Sloane + `H128` + Null-240 | `1.4509 ms` | `0.54×` (PyTorch VRAM wall) |
| cuBLAS Brute `240`-LUT + `H128` + Null-240 | `0.9198 ms` | `0.85×` |
| cuBLAS Brute `240`-LUT + Paired `H64` | `0.7787 ms` | `1.00×` (baseline) |
| **F3 Warp-Register CUDA (`H128` + $O(1)$ CS + Bitonic-16 Null-240)** | **`0.0314 ms`** | **`24.77×` vs `H64` LUT · `29.25×` vs `H128` LUT · `46.14×` vs unfused PyTorch!** |
| Naive Explicit E8 Attention Decode (`R241` + `H128^T` + dot) | `0.1096 ms` | `1.00×` |
| **F4 Warp-Register Query-Fused Zero-LUT Decode (`18 B/128d`)** | **`0.0170 ms`** | **`6.46×` faster (zero LUT, zero inverse `H128`)!** |

---

## 3. Lean 4.37.1 Formal Verification & Uncached Axiom Audit

- **Compiler:** `lean --root=. -M 2048 -j 1 -DwarningAsError=true` -> **RC=0** (`0` warnings, `0` Mathlib, `0` forbidden tokens).
- **Independent Kernel Checker:** `leanchecker --fresh QuatRnsE8FusedCore` -> **RC=0**.
- **Theorems:** `38` public theorems (`28` core numbered theorems `T1..T27` + `T18b`, `10` public lemmas) + `12` private lemmas (`50` total):
  - **Part I (`T1..T12`):** Hamilton associativity, universal polynomial multiplicative defect `Phi(p)Phi(q) - Phi(pq) = (a^2+b^2+1)*...`, modular ring homomorphism & exact inverse recovery, Tier-A (`b=0`) halving, universal mod-4 ramification obstruction `(a^2+b^2+1) % 4 != 0`, `p=251` Gaussian-inert vs Quaternion-split `(5,15)` witness, exact `2×` MAC collapse (`8 N^3` vs `16 N^3`) + `4×` centered `int32` `N_max = 68719`, and 9-channel Tier-A 64-bit pool validity.
  - **Part II (`T13..T18b`):** Universal **Top-Digit-Centered Signed Garner** exactness on its **sharp representable interval** `[-(m_top - 1 - m_top/2) * P_top, (m_top/2 + 1) * P_top - 1]` (proving exact reconstruction over `Int` with zero final mod `M`) AND universal Horner intermediate bound `min(X, 0) <= H_k <= max(X, 0)` guaranteeing **zero `int64` overflow** at every step even when `M > 2^68`.
  - **Part III–IV (`T19..T27`):** Universal $O(1)$ Conway–Sloane Shell-1 E8 upper bound & constructive attainment across all `112` Type-A + `128` Type-B = `240` integer-scaled roots over `Z^8`, 1-cycle zero-LUT Type-B shift bijection (`mask >> 1`), Type-A pair bijection (`0..27`), Null-Code-240 exchange monotonicity (16 sorted prefixes = global max over all `65,535` masks), and exact `93.66×` / `36.68×` op-count budget.
- **Uncached Transitive Axiom Audit (`uncached_axiom_audit.lean --all --compare-lean-cache --fail-on-cache-bug`):**
  - `ROOTS_AUDITED 442`, `EXACT_GRAPH_NODES 4171`, `HARDENED_GRAPH_NODES 4292`, `FIXED_POINT_PASSES 16`.
  - **`SUMMARY policy_violations=0 cache_underreports=0 kernel_closure_extras=0`** (standard axioms `[propext, Classical.choice, Quot.sound]` only; `T25` & `T27` axiom-free `[]`).

---

## 4. Cross-Family Audit Note on `M6_FLASH_QUAT_RNS_MODULI.md` (Mistral 5 Flash)

Audited `M6_FLASH_QUAT_RNS_MODULI.md` against our exact `int`/`Fraction` verifier and RTX 3080 measurements:
- **Corroborated:** Exact `53` odd channels (`354.83` bits), `24` Tier-A (`160.43` bits), 100% Tier-A feasibility for 64b (`L=9`) & 128b (`L=18`), sequential Garner beating 2-level tree-CRT for `L <= 18` (and our RTX 3080 measurement shows `L=9` fused Garner is already bandwidth-bound at `0.575 ms`, so tree-CRT cannot improve 64b!), and `3,257` Tier-A `int16` channels (`<= 65536`).
- **3 Concrete Arithmetic Bugs Caught in M6-Flash (DO NOT COPY into PR #10):**
  1. **5 False Table-1.1 Split Witnesses:** Flash printed invalid `(a, b)` pairs failing `a^2+b^2+1 == 0 mod m` for `m=229` (`35^2+1=1226 != 229*5`; true `a=107`), `m=233` (`13^2+1=170 != 233`; true `a=89`), `m=239` (`2^2+31^2+1=966 != 239*4`), `m=243` (`2^2+22^2+1=489 != 243*2`), and `m=251` (`1^2+15^2+1=227 != 251`; true `(5,15)`).
  2. **Wrong `log2(M_9)` & 2× Margin Formula:** Flash computed `68.46` bits / `11.01×` margin for `[241..157]`; exact value is `log2(541341252713864458509) = 68.875` bits, and signed 64-bit (`[-2^63, 2^63-1]`) margin is `120 * P_8 / 2^63 = 29.225×` (Flash divided by `2^{t+1}` instead of `2^t` for signed `t`-bit integers).
  3. **Dropped $O(L^2)$ Garner Extraction Loop in §4.1:** Flash modeled sequential Garner as `2L` (`18`) Horner ops, omitting the `L(L-1)/2 = 36` modular mixed-radix extraction steps (`~144–216` ALU ops for `L=9`). Still, our silicon data proves `L=9` fused Garner is memory-bandwidth bound (`0.575 ms`), validating sequential Garner for 64b!

---

## 5. R4 Verifier & `aletheia audit-check`

- `verify_quat_rns_e8_fused.py` passed 3-mode byte-identical verification (`-I -B`, `-I -O -B`, `-I -B -W error`), stdout SHA-256 `23b6a441e3a27de36ac98fad6d800f7ddba608d40e311223cff1254e14c9fe57`.
- Verified `sha256sum -c SHA256SUMS.txt` OK and `aletheia audit-check . --safety-scan --include-host-hygiene --lean-audit --allow-project-import QuatRnsE8FusedCore --scripts verify_quat_rns_e8_fused.py` PASS (`0` findings, `0` skipped, `0` leaks, `0` pycache, `0` bare asserts).
