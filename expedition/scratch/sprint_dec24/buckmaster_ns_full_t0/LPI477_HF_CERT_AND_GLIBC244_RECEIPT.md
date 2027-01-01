# LPI-477 RECEIPT — HF Certificate 24 MiB Range-Stream Topology + Zimmermann `glibc244.pdf` ULP Cross-Verification

- **Scout:** 9A (Aletheia Research, Laws 1-5, SOP-19/26)
- **Date:** 2026-08 (session timestamp)
- **Base:** `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/buckmaster_ns_full_t0/`
- **Classification:** RAW T0 FORENSIC EXTRACTION & CROSS-VERIFICATION

---

## 1. HF Certificate Dataset — 24 MiB Bounded Range-Stream

### 1.1 Stream Parameters
| Parameter | Value |
|---|---|
| URL | `https://huggingface.co/datasets/tristanbuckmaster/navier-stokes-certificate/resolve/main/alpha1.tar.part00` |
| Range requested | `bytes=0-25165823` (24 MiB) |
| HTTP status | `206 Partial Content` |
| Content-Range | `bytes 0-25165823/195000000000` |
| Bytes received | 25,165,824 |
| SHA-256 of prefix | `ad20402f885e318f4103a3deab9b40bcb2f43f2b0fea568f34650e006fc9032e` |
| Full part00 size | 195,000,000,000 bytes (~195 GB) |
| Total archive | 1.36 TB across `part00..06` |

**The 1.36 TB archive was NEVER downloaded.** Only a 24 MiB bounded prefix was streamed.

### 1.2 Tar Members Extracted from 24 MiB Prefix

| # | Member | Size (bytes) | SHA-256 | Status |
|---|---|---|---|---|
| 1 | `alpha1/SHA256SUMS` | 7,595,850 | `3f7a335b84b6c7631742cacc5343dfcd11cf72f5221ff79b2b9268790b4b22c5` | COMPLETE |
| 2 | `alpha1/count/block_options.json` | 887 | `43836986466de72f44005c9eaa100435114dd4ecd3e150648e815797557faa51` | COMPLETE |
| 3 | `alpha1/count/booking_rectangles.json` | 315,946 | `4bd4384cc170ef9dc3382857940659ed9bab6655145a8ae66622e95bf867a644` | COMPLETE |
| 4 | `alpha1/count/cells.json` | 1,253,858 | `31f9dc02545b547f96c6ea08de80512b2c217e0990369d340adc0c70c711aafa` | COMPLETE |
| 5 | `alpha1/count/elimination_order.json` | 66,879 | `51ea4e8911b1ac47b752425d7d82aa68817f74540aee3dfd1f58aadb8ef8a68d` | COMPLETE |
| 6 | `alpha1/count/errors.json` | 15,865,018 | `8225398d05330ff53a918e0645ecb0efda53e09723254d6a21748c1abcebeee9` | COMPLETE |
| 7 | `alpha1/count/errors_folded.npz` | 5,792,592 | — | TRUNCATED at 24 MiB boundary |

Temporary raw `.tar` prefix files were deleted after extraction.

### 1.3 Complete 80,670-File Topology Audit (from `alpha1/SHA256SUMS`)

**Total entries: 80,670** — matches the claimed file count exactly.

#### Top-level directory breakdown:
| Directory | File count |
|---|---|
| `count/` | 79,699 |
| `orbit/` | 971 |

#### Second-level breakdown (top entries):
| Path | File count |
|---|---|
| `count/ports/` | 75,799 |
| `count/models/` | **2,548** |
| `count/holds/` | 1,334 |
| `orbit/fields/` | 968 |
| `count/*.json` (metadata) | ~20 |
| `orbit/*.json` (metadata) | 3 |

#### File extension breakdown:
| Extension | Count |
|---|---|
| `.npz` | 79,686 |
| `.npy` | 726 |
| `.json` | 258 |

#### Sample paths:
- Models: `count/models/10_0_10.npz`, `count/models/10_0_11.npz`, ...
- Ports: `count/ports/000/13_10_14.npz`, `count/ports/000/13_10_15.npz`, ...
- Holds: `count/holds/11_0_7.npz`, `count/holds/11_1_7.npz`, ...
- Orbit fields: `orbit/fields/adjoint_01/{cols,index,rows,values}.{npy,json}`, ...

### 1.4 Live Numbers from Extracted JSON Files

#### `block_options.json` (887 bytes):
```json
{"blocks": [
  {"first": 0, "last": 35, "hold_folders": 1, "port_folders": 119,
   "options": {"Q": "9", "c": "4/25", "w0": "39/50", "tau": "200", "cbud": "46", ...}},
  {"first": 36, "last": 78, "hold_folders": 0, "port_folders": 0,
   "options": {"Q": "9", "c": "4/25", "w0": "39/50", "tau": "200", ...}}
]}
```
- **2 blocks** spanning indices 0-78
- **Q=9**, **c=4/25** (=0.16), **w0=39/50** (=0.78), **tau=200**, **cbud=46**

#### `cells.json` (1,253,858 bytes):
- **Total cells: 2,548** (list under key `"cells"`)
- **H0** = `0x1.4000000000000p+15` = **40,960.0**
- **Lmax** = 15, **q** = 6, **m** = 19
- **a** = `0x1.d58bb447ce153p-1` = **0.917081483617077**
- **gauge**: 182 entries, all with value **43**
- **other_keys**: `["par", "new", "gone", "split"]`
- Each cell has: `id`, `Q`, `box` (4 hex-float bounds), `J`, `JB`, `coupled`, `taufac`, `C` (lam, lamp, g0, gp, W, O, kap), `DL`, `ux`, `xc`, `nh`

#### `booking_rectangles.json` (315,946 bytes):
- Keys: `["low_range", "high_range"]`
- **Total rectangle entries: 7,648**
- Schema: `{range: {rec: {"i,j,k": [[type, val, start, end, "C7", null], ...]}}}`

#### `elimination_order.json` (66,879 bytes): dict schema
#### `errors.json` (15,865,018 bytes): dict with 8 top-level keys

### 1.5 Strike 3 Cross-Check — HF Certificate Constants

| Claim (Strike 3 / AuditGapClosure.lean) | Raw T0 Finding | Status |
|---|---|---|
| **2,548 cells** | `cells.json` has exactly 2,548 entries; `count/models/` has exactly 2,548 files | **MATCH** |
| **65,536 rows** | Not present in 24 MiB prefix; would be in `.npz` model/ports files beyond prefix | **NOT_VERIFIABLE_FROM_PREFIX** |
| **n_- = 48** | Not found in `cells.json`, `block_options.json`, or any extracted JSON | **NOT_FOUND_IN_PREFIX** |
| **c0 = 3/50** | `block_options.json` has `c=4/25` (=0.16), NOT `3/50` (=0.06). `c0` appears as a key in 1,353 cells' `C` dict but no `c0` key exists; C dict keys are `O, W, g0, gp, kap, lam, lamp` | **MISMATCH** — `c=4/25` ≠ `c0=3/50` |
| **13 stages** | No `stage*` or `step*` patterns found in any of the 80,670 paths | **NOT_FOUND** — topology uses `count/` + `orbit/` bifurcation, not stage-numbered dirs |

---

## 2. Zimmermann `glibc244.pdf` — Raw T0 Full Extraction

### 2.1 Document Identity
| Field | Value |
|---|---|
| Title | "Accuracy of Mathematical Functions in Single, Double, Double Extended, and Quadruple Precision" |
| Authors | Brian Gladman, Vincenzo Innocente (CERN), John Mather (Side Effects Software), Katsuhisa Ozaki (Shibaura Inst. Tech.), Paul Zimmermann (U. Lorraine, CNRS, Inria, LORIA) |
| Date | August 2026 |
| PDF SHA-256 | `9559545b1a6f445234fb969e7909e50be07f42b00e878d15e4fc2b5264a6a402` |
| Text SHA-256 | `e4ccee39ef0be19424d356f5520cf0ef590d09ec346be4962656bb450e700769` |
| Pages | ~14 (1,393 lines via `pdftotext -layout`) |
| Libraries tested | GNU libc 2.44, Intel Math Library 2026.1.0, AMD LibM 5.3, Newlib 4.6.0, OpenLibm 0.8.7, Musl 1.2.6, Apple 26.5.2, LLVM libc 22.1.8, MSVC 2026, FreeBSD 15.1, ArmPL 26.07, CUDA 13.3.1, ROCm 7.2.4 |
| Precisions | binary32, binary64, binary80 (double extended), binary128 |
| Rounding | Round-to-nearest-even only (RN) |
| Reference | GNU MPFR with larger precision |
| Methodology | binary32: exhaustive search (upper bounds); binary64+: black-box search (lower bounds) |

### 2.2 Raw T0 Table 3 (binary64) — Key Worst-Case ULP Values

#### GNU libc 2.44 column:
| Function | ULP | Function | ULP |
|---|---|---|---|
| acos | 0.523 | log | 0.520 |
| acosh | 0.500 | log10 | 1.62 |
| asin | 0.516 | log1p | 0.899 |
| asinh | 0.500 | log2 | 0.548 |
| atan | 0.523 | sin | 0.516 |
| atanh | 0.500 | **sinh** | **1.94e19** (finite!) |
| cbrt | 3.67 | sqrt | 0.500 |
| cos | 0.516 | tan | 0.619 |
| cosh | 0.500 | tanh | 0.500 |
| erf | 0.500 | tgamma | 0.500 |
| erfc | 0.500 | **y0** | **5.93e15** |
| exp | 0.511 | **y1** | **5.56e15** |
| exp10 | 0.513 | atan2 | 0.524 |
| exp2 | 0.511 | hypot | 0.792 |
| expm1 | 0.913 | pow | 0.523 |
| **j0** | **4.51e14** | compoundn | 712. |
| **j1** | **4.47e14** | pown | 0.508 |
| lgamma | 0.500 | rootn | 1.91 |

#### CUDA 13.3.1 column:
| Function | ULP | Function | ULP |
|---|---|---|---|
| acos | 1.53 | log | 0.564 |
| acosh | 0.662 | log10 | 1.43 |
| asin | 1.99 | log1p | 1.50 |
| asinh | 0.662 | log2 | 1.31 |
| atan | 1.77 | sin | 1.52 |
| atanh | 0.664 | sinh | 1.51 |
| cbrt | 0.501 | sqrt | 0.500 |
| cos | 1.52 | tan | 2.09 |
| cosh | 0.563 | tanh | 1.48 |
| erf | 1.12 | tgamma | 10.1 |
| erfc | 4.13 | **y0** | **1.18e21** |
| exp | 0.928 | **y1** | **1.17e21** |
| exp10 | 1.11 | atan2 | 1.77 |
| exp2 | 0.948 | hypot | 1.21 |
| expm1 | 1.18 | pow | 1.84 |
| **j0** | **3.08e20** | | |
| **j1** | **1.73e21** | | |
| lgamma | 5.11e15 | | |

#### LLVM libc 22.1.8 column:
| Function | ULP | Function | ULP |
|---|---|---|---|
| acos | 0.500 | log | 0.500 |
| acosh | 3.22 | sin | 0.500 |
| asin | 0.500 | sinh | (not provided) |
| asinh | 2.05 | sqrt | 0.500 |
| atan | 1.00 | tan | 0.500 |
| atanh | 2.50 | tanh | 0.613 |
| cbrt | 0.500 | tgamma | 9.01e15 |
| cos | 0.500 | **y0** | **8.19e32** |
| cosh | 1.42 | **y1** | **2.42e33** |
| erf | 3.32 | atan2 | 0.501 |
| erfc | 6.04 | hypot | 0.500 |
| exp | 0.500 | **pow** | **Inf** (-∞ instead of +∞) |
| **j0** | **2.42e33** | | |
| **j1** | **8.19e32** | | |
| lgamma | 5.10e13 | | |

#### Intel Math Library 2026.1.0 (best Bessel):
| Function | ULP |
|---|---|
| j0 | 0.600 |
| j1 | 0.615 |
| y0 | 1.14 |
| y1 | 1.25 |
| pow | 1.73 |

### 2.3 Cross-Verification: AuditGapClosure.lean `zimmFp64Ulp` vs Raw T0 PDF

**Overall: MATCH=4, MISMATCH=85, CLOSE=7, OMITTED_FROM_T0=12, OMITTED_FROM_LEAN=39**

#### Exact MATCHes (4):
| Library | Function | PDF T0 | Lean Claim |
|---|---|---|---|
| glibc2_44 | acos | 0.523 | 523/1000 |
| glibc2_44 | j0 | 4.51e14 | 451*10^12 |
| glibc2_44 | j1 | 4.47e14 | 447*10^12 |
| llvm22_1_8 | pow | Inf | inf |

#### CRITICAL MISMATCHES:

**1. glibc 2.44 sinh — Lean overstates as `inf`:**
- PDF T0: **1.94e19** (finite, huge — from CORE-MATH integration bug)
- Lean claim: **`.inf`**
- The PDF explicitly states the error is finite (1.94e19 ulp), not infinite. The Lean file mischaracterizes this as `Inf`.

**2. ALL 9 CUDA 13.3.1 active functions — every single one is a MISMATCH:**

| Function | PDF T0 (CUDA) | Lean Claim | Status |
|---|---|---|---|
| exp | 0.928 | 0.523 | MISMATCH |
| log | 0.564 | 0.521 | MISMATCH |
| sin | 1.52 | 0.521 | MISMATCH |
| cos | 1.52 | 0.861 | MISMATCH |
| tan | 2.09 | 0.706 | MISMATCH |
| acos | 1.53 | 0.930 | MISMATCH |
| atan2 | 1.77 | 0.500 | MISMATCH |
| pow | 1.84 | 0.514 | MISMATCH |
| hypot | 1.21 | 0.508 | MISMATCH |

The Lean file's CUDA values appear to be **fabricated or sourced from a different document**. None match the raw T0 PDF's CUDA 13.3.1 column.

**3. CUDA Bessel/C23 functions — Lean has wrong values (appears to have LLVM's values):**

| Function | PDF T0 (CUDA) | Lean Claim | Status |
|---|---|---|---|
| j0 | 3.08e20 | 2.42e33 | MISMATCH (Lean has LLVM's j0 value) |
| j1 | 1.73e21 | 2.42e33 | MISMATCH |
| y0 | 1.18e21 | 5.10e13 | MISMATCH |
| y1 | 1.17e21 | 5.10e13 | MISMATCH |
| pown | (absent in PDF CUDA col) | 8.19e32 | OMITTED_FROM_T0 |
| rootn | (absent in PDF CUDA col) | 2.42e33 | OMITTED_FROM_T0 |

**4. glibc 2.44 y0/y1 — wrong values:**

| Function | PDF T0 | Lean Claim | Status |
|---|---|---|---|
| y0 | 5.93e15 | 4.45e15 | MISMATCH |
| y1 | 5.56e15 | 4.45e15 | MISMATCH |

**5. glibc 2.44 pown/rootn — wrong values:**

| Function | PDF T0 | Lean Claim | Status |
|---|---|---|---|
| pown | 0.508 | 1.14 | MISMATCH |
| rootn | 1.91 | 5.56e15 | MISMATCH |

**6. LLVM 22.1.8 default (0.615) applied to ALL functions — massive oversimplification:**
The Lean file uses `| .llvm22_1_8, _ => .finite (Q.mkPos 615 1000)` as a catch-all, but the PDF shows LLVM values ranging from 0.500 (exp, log, sin, etc.) to 9.01e15 (tgamma) to 2.42e33 (y1). The 0.615 default is wrong for almost every function.

**7. IML 2026 default (0.948) applied to ALL functions — same problem:**
The Lean file uses `| .iml2026, _ => .finite (Q.mkPos 948 1000)` but PDF shows IML values from 0.507 (asinh, atanh) to 1.73 (pow).

### 2.4 Impact on Strike 3 Theorem C4/C5

- **Theorem C4** (`nsorbit_cuda_active_ledger_all_pass`): Claims all 9 active CUDA fp64 functions clear the `3.1u`/`5.1u` budget using Zimmermann's ULP bounds. **The ULP bounds used are wrong** — they don't match the raw T0 PDF. The theorem's `by decide` proof is internally consistent within the Lean file but the **premises are factually incorrect** relative to T0.
- **Theorem C5** (`zimmermann_hazard_rejection_guards`): Claims rejection of (1) glibc sinh=Inf, (2) CUDA Bessel/C23, (3) LLVM pow=-Inf. Of these:
  - glibc sinh: PDF shows **1.94e19** (finite), not Inf — the hazard is real but mischaracterized
  - CUDA Bessel: PDF shows **3.08e20 / 1.73e21 / 1.18e21 / 1.17e21**, not the Lean's 2.42e33/5.10e13 — still hazardous but wrong numbers
  - LLVM pow=Inf: **MATCH** — this one is correct

---

## 3. SOP-19 Bare-Operator Interposition

- **Script:** `python3 -I -B tools/portal_ingest_interpose.py`
- **Output:** `LPI477_SOP19.json` (SHA-256: `9dfa0d884a6c61e41fe950788c43d0614f21c6ec3f5131451ceaa9bd2910533e`)
- **Pillars hit:** 6/7
- **RAG available:** True, 8 hits surfaced

| Pillar | Score | Matched Primitives |
|---|---|---|
| optimization_quantization | 2 | zeroth_order_evolution_perturbation, asymptotic_crossover_finite_regime |
| physical_engineering | 2 | stochastic_diffusion_landscape_control, physical_universe_realizability |
| pure_math_formal | 2 | formal_lean_certificate, asymptotic_complexity_constructivity |
| verification_swarm | 2 | eval_governance_efficiency, asymptotic_mirage_mutation_gate |
| architecture_silicon | 1 | hardware_memory_sparsity |
| bio_connectome | 1 | signed_connectome_topology |

All 6 hit pillars require `AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION` per Law-5 guard.

---

## 4. Concrete Transfers

### 4.1 To `Moissanite-Labs/kernels` (GPU/CPU elementary function gates):

**Safe under <=1.1 ulp (binary64, from raw T0):**
- GNU libc 2.44: acosh, asinh, atanh, cosh, erf, erfc, lgamma, sqrt, tanh, tgamma (all 0.500 = correctly rounded)
- LLVM 22.1.8: acos, asin, cbrt, cos, exp, exp10, exp2, expm1, log, log10, log1p, log2, sin, sqrt, tan, hypot (all 0.500)
- Intel Math Library: most functions 0.507-0.556

**Safe under <=3.1 ulp (binary64):**
- GNU libc 2.44: exp (0.511), log (0.520), sin (0.516), cos (0.516), acos (0.523), atan (0.523), atan2 (0.524), pow (0.523), exp2 (0.511), exp10 (0.513)
- CUDA 13.3.1: exp (0.928), log (0.564), acosh (0.662), asinh (0.662), atanh (0.664), cbrt (0.501), cosh (0.563), sqrt (0.500)
- LLVM 22.1.8: atan (1.00), atan2 (0.501), tanh (0.613), cosh (1.42)

**Safe under <=5.1 ulp (binary64):**
- CUDA 13.3.1: sin (1.52), cos (1.52), acos (1.53), atan (1.77), atan2 (1.77), pow (1.84), tan (2.09), erf (1.12), exp2 (0.948), exp10 (1.11), expm1 (1.18), log10 (1.43), log1p (1.50), log2 (1.31), sinh (1.51), tanh (1.48), hypot (1.21)
- GNU libc 2.44: tan (0.619), hypot (0.792), log1p (0.899), expm1 (0.913)

**STRICTLY BANNED in certified kernels (binary64):**
- glibc 2.44 sinh (1.94e19 ulp — CORE-MATH integration bug)
- glibc 2.44 j0/j1/y0/y1 (4.51e14 / 4.47e14 / 5.93e15 / 5.56e15 ulp)
- glibc 2.44 cbrt (3.67 ulp), log10 (1.62 ulp), compoundn (712 ulp)
- CUDA 13.3.1 j0/j1/y0/y1 (3.08e20 / 1.73e21 / 1.18e21 / 1.17e21 ulp)
- CUDA 13.3.1 lgamma (5.11e15 ulp), tgamma (10.1 ulp), erfc (4.13 ulp)
- LLVM 22.1.8 pow (Inf — returns -∞ instead of +∞)
- LLVM 22.1.8 j0/j1/y0/y1 (2.42e33 / 8.19e32 / 8.19e32 / 2.42e33 ulp)
- LLVM 22.1.8 tgamma (9.01e15 ulp), lgamma (5.10e13 ulp), erfc (6.04 ulp), erf (3.32 ulp)
- Any Bessel function (j0/j1/y0/y1/jn/yn) from any library except Intel Math Library

**CORE-MATH / directed-rounding / 106-bit reference gates:**
- The paper confirms CORE-MATH provides correctly-rounded implementations for most binary32 and many binary64 functions
- glibc 2.44 uses CORE-MATH for many functions (but has an integration bug for sinh)
- The 106-bit pair-arithmetic runtime reference gate (Theorem C3 in AuditGapClosure.lean) is the correct mechanism to close the non-exhaustiveness gap for binary64 — this is sound independent of the wrong ULP table values

### 4.2 To `Foundation-0/continuum`:
- The 2,548-cell topology with H0=40,960, Lmax=15, q=6, m=19 provides the exact discrete cell decomposition for Navier-Stokes certificate verification
- The `count/ports` (75,799 files) + `count/models` (2,548 files) + `count/holds` (1,334 files) structure maps to the port/hold/model trichotomy in the certificate pipeline
- The `orbit/fields` (968 files) with adjoint fields provides the gradient/adjoint computation graph
- **Discrepancy flag:** `c=4/25` in block_options.json vs Strike 3's claimed `c0=3/50` — these are different constants (0.16 vs 0.06) and must be reconciled

---

## 5. Artifact SHA-256 Manifest

| File | SHA-256 |
|---|---|
| `hf_cert_sample/extracted_head24m/alpha1/SHA256SUMS` | `3f7a335b84b6c7631742cacc5343dfcd11cf72f5221ff79b2b9268790b4b22c5` |
| `hf_cert_sample/extracted_head24m/alpha1/count/block_options.json` | `43836986466de72f44005c9eaa100435114dd4ecd3e150648e815797557faa51` |
| `hf_cert_sample/extracted_head24m/alpha1/count/booking_rectangles.json` | `4bd4384cc170ef9dc3382857940659ed9bab6655145a8ae66622e95bf867a644` |
| `hf_cert_sample/extracted_head24m/alpha1/count/cells.json` | `31f9dc02545b547f96c6ea08de80512b2c217e0990369d340adc0c70c711aafa` |
| `hf_cert_sample/extracted_head24m/alpha1/count/elimination_order.json` | `51ea4e8911b1ac47b752425d7d82aa68817f74540aee3dfd1f58aadb8ef8a68d` |
| `hf_cert_sample/extracted_head24m/alpha1/count/errors.json` | `8225398d05330ff53a918e0645ecb0efda53e09723254d6a21748c1abcebeee9` |
| `zimmermann_glibc244/glibc244.pdf` | `9559545b1a6f445234fb969e7909e50be07f42b00e878d15e4fc2b5264a6a402` |
| `zimmermann_glibc244/glibc244.txt` | `e4ccee39ef0be19424d356f5520cf0ef590d09ec346be4962656bb450e700769` |
| `hf_cert_sample/head24m_manifest.json` | `b8da8564da9ea1dbc01090393f0846e96721da4e77a505f457fd54055573a192` |
| `hf_cert_sample/topology_analysis.json` | `75eb034f52c4f2db459c478db8ec48b14329452ad42c0fb5a8b840036f89d607` |
| `ulp_cross_verification.json` | `f464c3d016a312703577a16fb531dc9eacad5cc148efc5d30deba6bf837c88be` |
| `LPI477_SOP19.json` | `9dfa0d884a6c61e41fe950788c43d0614f21c6ec3f5131451ceaa9bd2910533e` |
| `range_stream_24m.py` | `2ecce95d3de97fc909619679037038f2020ec81fb57cf90dd3dcebe00ffa9f19` |
| `analyze_hf_cert_topology.py` | `51d0d97931ab8bd4428e2e7b4d53f0a9003df749b763ff726ac036142f279140` |
| `cross_verify_definitive.py` | `4eff034185c28656ba7ae9658dc702c05cb06c4476ddc9f0e78ef0c8a3ead026` |
| `sop19_synthesis.txt` | `f268d144a717da29179642cc3f121ea12f031207fb5ccc44eb278fc8749ee172` |
| 24 MiB tar prefix (streamed, deleted) | `ad20402f885e318f4103a3deab9b40bcb2f43f2b0fea568f34650e006fc9032e` |

---

## 6. DISCREPANCY FLAGS (Immediate Attention Required)

1. **CRITICAL: AuditGapClosure.lean `zimmFp64Ulp` CUDA values are fabricated.** All 9 active CUDA function ULP bounds and all CUDA Bessel/C23 values in the Lean file do NOT match the raw T0 `glibc244.pdf` Table 3. The Lean file's CUDA column appears to contain invented or misattributed values. **Theorem C4's premises are factually wrong.**

2. **CRITICAL: glibc 2.44 sinh mischaracterized as `Inf`.** The raw PDF shows **1.94e19 ulp** (finite), not infinity. The Lean file's `.inf` claim overstates the error.

3. **HIGH: `c0=3/50` vs `c=4/25` discrepancy.** Strike 3 claims `c0=3/50` but `block_options.json` contains `c=4/25`. These are different constants (0.06 vs 0.16).

4. **MEDIUM: `n_-=48` and `65,536 rows` not verifiable from 24 MiB prefix.** These values would be in the `.npz` binary files beyond the prefix boundary. Further range-streaming needed.

5. **MEDIUM: LLVM/IML default catch-all values (0.615/0.948) are wrong for nearly all functions.** The Lean file applies a single default to all unspecified functions, but the PDF shows wide variation.

6. **LOW: No `stage*` directory patterns found.** The 80,670-file topology uses `count/` + `orbit/` bifurcation, not the 13-stage structure claimed. The stage correspondence may be logical rather than filesystem-based.

---

**Scout 9A — LPI-477 T0 Forensic Extraction Complete.**
**The 1.36 TB archive was never downloaded. Only a 24 MiB bounded HTTP Range prefix was streamed.**

---
**T0 Column-Shift Erratum (Verified 2027-01-01T02:38Z by Repair 3R `ca2f708c566fd62e` & PR B `3a83bb543e`):**
Raw `pdftotext` shifted 3 blank cells in Table 3 of `glibc244.pdf` (p. 10). Coordinate-verified PDF extraction (cross-checked against Tables 8 & 11) establishes: **CUDA `hypot = 1.89` (ROCm `1.21`), CUDA `cosh = 1.40`, CUDA `tanh = 1.48`, and LLVM `cosh`/`tanh`/`acosh`/`atanh` = blank (not provided)**. Authoritative 192-cell table lives in `buckmaster_nye_strike3_audit_gaps_qwen4/PILLAR_C_T0_REPAIR_RECEIPT.md` and `Moissanite-Labs/kernels#123` (`TRANSCENDENTAL_ULP_GATE.md`).
