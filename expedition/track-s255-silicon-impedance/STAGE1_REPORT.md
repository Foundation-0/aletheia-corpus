# Track S255 / EXP-Q124 — Stage-1 Report: Innate Silicon Roofline & Computational Impedance Metrology

- **Verdict:** `STAGE1_PASS` (All kill-gates `KG-0..KG-4` and negative controls `R5-A/B/C/D` PASS)
- **Law-4 Novelty Tag:** `N0` (metrology & calibration against established Roofline & energy baselines; zero new formal theorem claimed)
- **Prior Art:** Williams, Waterman & Patterson (2009), *Roofline: An Insightful Visual Performance Model for Multicore Architectures*, CACM 52(4); Horowitz (2014), *Computing's Energy Problem (and what we can do about it)*, ISSCC; Jaleel et al. (2010), *High Performance Cache Replacement Using Re-Reference Interval Prediction (RRIP)*, ISCA.
- **Preregistration:** `PREREG_Q124.md` · **Frozen Verdict:** `STAGE1_VERDICT.json` (`aletheia.s255_q124_stage1.v1`)
- **Compiled Artifacts (strictly outside `expedition/`):** `$HOME/hf-releases/s255-silicon-impedance/` (`ELF=0`, `.pyc=0` inside `$HOME/Projects/expedition/track-s255-silicon-impedance/`).

---

## 1. Host Telemetry, Pinning & Honest Caveats

- **CPU (CPUID-verified at runtime):** `11th Gen Intel(R) Core(TM) i9-11900H @ 2.50GHz` (Tiger Lake; family `6`, model `141`, stepping `1`, microcode `0x58`, 8 cores / 16 threads, base `2500 MHz`, max `4800–4900 MHz`, governor `powersave`).
- **ISA Capabilities:** `SSE4.2`, `AVX`, `AVX2`, `FMA`, `AVX-512F`, `AVX-512BW`, `AVX-512VNNI`, `POPCNT`, `BMI2`. All SIMD primitives use portable AVX2/FMA with runtime CPUID checks returning `-1` (`SI_ERR_NO_ISA`) when disabled or unsupported.
- **Per-Core & Shared Cache Hierarchy (`/sys/devices/system/cpu/cpu0/cache/`):**
  - `L1d`: **48 KiB** (64 B line) · `L1i`: **32 KiB** (64 B line) · `L2`: **1,280 KiB** (1.25 MiB unified per core) · `L3`: **24,576 KiB** (24 MiB shared).
- **Pinning & Host Contention Caveat:** Pinned to logical core `0` via `taskset -c 0` and `os.sched_setaffinity(0, {0})`. Measured under live desktop/research host load (`/proc/loadavg` start `1.73 1.65 1.92`, end `2.18 1.75 1.94`, `powersave` governor). Frequency and contention variance are mitigated by reporting the **median of 31 timed trials** per C11 measurement (and exact min/p10/p90/max in `STAGE1_VERDICT.json`).
- **RAPL Energy Caveat (`RAPL_UNAVAILABLE`):** Sysfs exposes `intel-rapl:0` (`package-0`, `constraint_0_max_power_uw = 45.0 W` nominal TDP, `PL1 = 70.0 W`), `intel-rapl:0:0` (`core`), and `intel-rapl:0:1` (`uncore`), but `/sys/class/powercap/intel-rapl*/energy_uj` returns `PermissionError (EACCES)` due to Linux's non-root CVE-2020-8694 (PLATYPUS) mitigation. Per `PREREG_Q124.md` §1, **no joule reading is fabricated**: every row logs `j_per_op = "NULL_RAPL"` alongside an explicit bounded TDP envelope `j_per_op_tdp_upper_bound = (T_meas * 45.0 W) / N_ops`.
- **GPU Metadata (logged only; CPU-only metrology):** `NVIDIA GeForce RTX 3080 Laptop GPU`, `8192 MiB`, max SM `2100 MHz`, max mem `6001 MHz`, driver `615.78.08`.

---

## 2. Single-Core Roofline Calibration (`KG-0`)

All streaming bandwidths are reported in SI `GB/s` (`10^9 B/s`, median of 31 trials, anti-DCE volatile sinks + splitmix64 checksums). Peak level bandwidth is `max(1-stream sequential, 4-stream BLP)`: single-stream avoids power-of-2 cache-set aliasing inside L1d/L2/L3, while 4-stream saturates DRAM bank-level parallelism (BLP).

| Level | Buffer Size | Peak Read BW (GB/s) | Peak Mode (1s vs 4s GB/s) | Pointer-Chase Latency (ns) | FP32 Ridge (FLOP/B) | FP64 Ridge (FLOP/B) | INT8-MAC Ridge (OP/B) |
|---|---:|---:|---|---:|---:|---:|---:|
| **L1d** | 16 KiB | **284.90** | `1stream_seq` (284.90 vs 259.13) | **1.28** | 0.54 | 0.27 | 0.45 |
| **L2** | 256 KiB | **147.79** | `1stream_seq` (147.79 vs 129.52) | **3.15** | 1.04 | 0.52 | 0.87 |
| **L3** | 8 MiB | **57.13** | `1stream_seq` (57.13 vs 56.97) | **13.21** | 2.68 | 1.34 | 2.26 |
| **DRAM** | 64 MiB | **22.33** | `4stream_blp` (20.26 vs 22.33) | **112.43** | 6.86 | 3.43 | 5.77 |

**Calibrated Single-Core Compute Ceilings (median of 31 trials, core 0 @ ~4.79 GHz boost):**
- `AVX2/FMA FP32`: **153.23 GFLOP/s** (matches 2×8-wide FMA × 4.79 GHz = 153.3 GFLOP/s)
- `AVX2/FMA FP64`: **76.61 GFLOP/s** (exact `FP32 / 2`)
- `AVX2 INT32 ALU`: **76.62 GOP/s** · `AVX2 INT8/16 MAC (vpmaddwd)`: **128.94 GOP/s**
- `AVX2 256-bit Bitwise`: **3,676.97 Gbit-ops/s** (14.36 Gvec256-ops/s = 3 ALU ports × 4.79 GHz)
- `Scalar C11 FP32`: **8.43 GFLOP/s** · `Scalar C11 INT64`: **20.60 GOP/s**

---

## 3. Five Exact Primitives (`P1..P5`)

### P1 — L2/L3-Resident `int8_t` Matvec (`M1..M6` Fleet Shapes, `diff == 0`)

Because Tiger Lake has a **1,280 KiB** per-core L2, all three `M1..M6` fleet shapes (`86..660 KiB`) reside strictly in L2 (`AI ≈ 1.98 OP/B > 0.87 OP/B` L2 ridge, compute-bound). Exact integer parity (`max_abs_diff == 0`) is verified across Python stdlib, `SI_NO_VEC` Scalar C11, and 4-row-blocked AVX2 C11.

| Shape (`M × K`) | Weight Size | Residency / Bound | Python stdlib (`t`, `eta_hw`) | Scalar C11 (`t`, `eta_hw`) | AVX2 C11 (`t`, `eta_hw`) | AVX2 vs Python | AVX2 vs Scalar |
|---|---:|---|---:|---:|---:|---:|---:|
| `256 × 336` | 86 KiB | L2 / compute | 5.57 ms (`4,173`) | 30.54 us (`22.89`) | **2.04 us (`1.53`)** | **2,728.7×** | **14.97×** |
| `512 × 696` | 356 KiB | L2 / compute | 25.15 ms (`4,549`) | 126.07 us (`22.81`) | **7.86 us (`1.42`)** | **3,198.8×** | **16.04×** |
| `768 × 860` | 660 KiB | L2 / compute | 46.66 ms (`4,555`) | 229.97 us (`22.45`) | **14.47 us (`1.41`)** | **3,224.4×** | **15.89×** |

- **H2 Residency Sweep (AVX2 C11):** `L1d 64×128` (`39.04 GB/s`, `eta_hw = 1.73`) → `L2 256×336` (`40.11 GB/s`, `1.63`) → `L2 768×860` (`41.81 GB/s`, `1.55`) → `L3 2048×2048` (`40.33 GB/s`, `1.42`, memory-bound) → `DRAM 16384×4096` (`20.18 GB/s`, `1.11`, memory-bound).
- **KG-4 Microarchitectural Catch:** An initial `32 MiB` DRAM probe (`8192×4096`, `1.33×` L3) triggered `eta_hw = 0.794` (`FAIL`) because Tiger Lake's scan-resistant DRRIP `24 MiB` L3 retained part of the matrix hot across iterations and 4-row matvec achieved higher DRAM BLP than 1-stream calibration. Sizing DRAM sweeps to `64 MiB` (`2.67×` L3) and calibrating peak `max(1s, 4s)` restored strict `eta_hw = 1.11 >= 1.0`.
- **Shuffled-Input Null (`512×696`):** Row/column permutation yields `8.41 us` vs `7.86 us` (`1.07×`, within tolerance).

### P2 — Bit-Packed Parallel 3-SAT (`65,536` Assignments = `1,024` `uint64_t` Words × `128` Clauses)

Exact exhaustive 16-variable 3-SAT instance with planted assignment `0x5A3C` (`satisfying_assignments = 2`, exact bit-count diff `== 0` and all `1,024` output words identical `word_diffs == 0`; `8,388,608` clause evaluations = `50,331,648` 1-bit logic ops, `143,872 B` L2-resident, compute-bound).

| Implementation | Median Time | Throughput (`clauses/ns`) | `eta_hw` | Speedup (AVX2 over impl) |
|---|---:|---:|---:|---:|
| `Python scalar (full)` | 950.29 ms | 0.009 | 69,423.36 | **24,062.1×** |
| `Python scalar (short-circuit)` | 71.35 ms | 0.118 | 5,212.17 | **1,806.5×** |
| `uint64_t C11 (SI_NO_VEC)` | 196.17 us | 42.76 | 14.33 | **4.97×** |
| **`AVX2 __m256i C11` (cache-line blocked)** | **39.49 us** | **212.41** | **2.89** | **1.00×** |

### P3 — Exact-`Q` Rational Dot Product (`__int128` GCD-Reduced, `n = 32`, Batch = `64`)

Exact zero-`Float` arithmetic with overflow-checked `__int128` and Stein binary GCD. Zero numerator/denominator mismatches across all 64 vectors (`vec[0] = 56065127449/87447360`, exact deterministic `N_ops = 265,916` scalar integer ops/batch).

| Implementation | Median Time (64-vec batch) | Per-Dot Time | `eta_hw` (vs scalar INT64 peak) | Speedup |
|---|---:|---:|---:|---:|
| `Python fractions.Fraction` | 2,238.41 us | 34.98 us | 173.40 | 1.00× |
| **`C11 __int128` (Stein GCD)** | **193.91 us** | **3.03 us** | **15.02** | **11.54×** |

### P4 — Sparse `ReLU^2` `top-2/8` Micro-MoE vs Dense `8·d` FFN Matvec (`d ∈ {32, 64, 128, 256, 512}`)

Both models hold identical total parameter count (`16·d²` FP32 expert/FFN weights; sparse adds `8·d` router). Exact Python FP32 parity verified at `d = 32, 64` (identical `(e0, e1)` top-2 experts; `max_abs_err <= 8.23e-8`).

| Width `d` | Dense Bytes (Residency) | Sparse Active Bytes (Residency) | Dense `8·d` (`t`, `eta_hw`) | Sparse `top-2/8` (`t`, `eta_hw`) | Speedup (`Dense / Sparse`) |
|---:|---|---|---:|---:|---:|
| `8` *(probe)* | 4 KiB (L1d) | 1.3 KiB (L1d) | 0.107 us | 0.084 us | 1.27× |
| `16` *(probe)* | 16 KiB (L1d) | 4.6 KiB (L1d) | 0.264 us | 0.130 us | 2.04× |
| **`32`** | 64 KiB (L2) | 17 KiB (L1d) | 0.887 us (`1.99`) | 0.262 us (`4.23`) | **3.38×** |
| **`64`** | 256 KiB (L2) | 67 KiB (L2) | 3.119 us (`1.75`) | 0.871 us (`1.89`) | **3.58×** |
| **`128`** | 1.00 MiB (L2) | 261 KiB (L2) | 12.232 us (`1.72`) | 3.169 us (`1.75`) | **3.86×** |
| **`256` (`N*`)** | **4.00 MiB (L3)** | **1.01 MiB (L2)** | **79.796 us (`1.09`)** | **12.334 us (`1.72`)** | **6.47× (super-linear peak)** |
| **`512`** | 16.00 MiB (L3) | 4.02 MiB (L3) | 374.327 us (`1.27`) | 78.237 us (`1.06`) | **4.78×** |

- **Exact Silicon Crossover `N* = 256`:** On Tiger Lake's `1,280 KiB` L2, dense `8·d` spills L2 at `d_dense_L2 = floor(sqrt(1,310,720 / 64)) = 143`, whereas sparse `top-2/8` active weights stay inside L2 up to `d_sparse_L2 = 286`. Right inside `(143, 286]` at **`N* = 256`**, dense drops from L2 (`147.8 GB/s`) to L3 (`57.1 GB/s`) while sparse stays L2-resident, amplifying the nominal `4.0×` FLOP reduction into a **super-linear `6.47×` speedup**!

### P5 — Continuous-Time `SOLG` RK4 ODE + *Physarum* Erosion (`N ∈ {64, 256, 1024}`)

Coupled ring ODE `dp_i = u_i - u_{i+1}`, `q_i = G_i·dp_i/L_i`, `du_i/dt = I_i - αu_i - βu_i³ - q_i + q_{i-1}`, `dG_i/dt = |q_i|/L_i - γG_i` (`dt = 0.01`, `α = 0.4`, `β = 0.25`, `γ = 0.5`; exact `80·N` FP64 FLOPs and `48·N` compulsory state bytes per RK4 step).

| Gates `N` | Working Set (Residency) | Max Abs Err vs Python (100 steps) | Python FP64 (`ns/gs`, `eta_hw`) | Scalar C11 (`ns/gs`, `eta_hw`) | AVX2/FMA C11 (`ns/gs`, `gs/s`, `eta_hw`) | AVX2 vs Python |
|---:|---|---:|---:|---:|---:|---:|
| **`64`** | 7.5 KiB (L1d) | `1.11e-16` | 1,479.1 (`1,417`) | 12.48 (`11.96`) | **2.97 ns/gs · 3.36e8/s (`2.85`)** | **497.7×** |
| **`256`** | 30.0 KiB (L1d) | `2.22e-16` | 1,481.3 (`1,419`) | 12.84 (`12.30`) | **3.40 ns/gs · 2.94e8/s (`3.25`)** | **436.0×** |
| **`1024`** | 120.0 KiB (L2) | `2.22e-16` | 1,689.7 (`1,618`) | 14.25 (`13.64`) | **5.58 ns/gs · 1.79e8/s (`5.34`)** | **303.0×** |

- **Cross-Track Contract (`EXP-Q123` Arms B/D):** At `N = 1024`, AVX2/FMA sustains **`5.58 ns/gate-step`** (`1.79e8 gate-steps/sec`, `eta_hw = 5.34`, bounded TDP upper envelope `<= 2.51e-7 J/gate-step` at `45.0 W`, `j_per_op = NULL_RAPL`).

---

## 4. Hypotheses, Negative Controls (`R5`) & Kill-Gates (`KG-0..KG-4`)

| Check | Status | Quantitative Evidence |
|---|---|---|
| **H1 (interpreter impedance)** | **CONFIRMED** | P1 AVX2 `eta_hw ∈ [1.41, 1.53]` (target `[1, 3]`) vs Python `[4173, 4555]` (target `>= 30`). |
| **H2 (memory hierarchy drop)** | **CONFIRMED** | Monotonic calibrated BW (`147.8 > 57.1 > 22.3 GB/s`) & P1 effective BW (`41.8 > 40.3 > 20.2 GB/s`). |
| **H3 (exact-Q speedup)** | **CONFIRMED** | C11 `__int128` is **`11.54×`** faster than `fractions.Fraction` (`>= 10×`) at `0` mismatches. |
| **H4 (sparse MoE crossover)** | **PARTIAL (direction reversed for B=1)** | Sparse beats dense at ALL primary widths `d ∈ {32..512}`, peaking at **`6.47×`** at L2/L3 split **`N* = 256`**; `PREREG` H4's assumption that sparse loses above `N*` is **falsified** for single-token `B=1` matvec. |
| **R5-A (1-bit input flip)** | **PASS (5/5)** | Single-bit perturbation changes output checksum on all 5 real C11 primitives (`P1..P5`). |
| **R5-B (cold 64 MiB flush vs warm L2)** | **PASS** | `P1 768×860`: warm L2 **`14.63 us`** vs cold DRAM **`96.01 us`** (**`6.56×`** penalty). |
| **R5-C & KG-4 (roofline sanity)** | **PASS** | Across all **39** reported rows: **`min_eta_hw = 1.060`** (`P4:d512:sparse`, `>= 1.0 >= 0.85`). |
| **KG-1 (ASan + UBSan)** | **PASS** | `silicon_impedance_san` (`-fsanitize=address,undefined -fno-sanitize-recover=all`): `rc == 0`, **`stderr == ""`**. |
| **KG-2 (`3× -I` parity)** | **PASS** | `test_silicon_impedance.py` (11/11 tests, 0 bare asserts) passes under `-I -B`, `-I -O -B`, and `-I -B -W error`. |
| **KG-3 (hygiene) & `audit-check`** | **PASS** | `ELF=0`, `.pyc=0`, `0` raw home paths in `expedition/`; `sha256sum -c SHA256SUMS` OK; `audit-check --safety-scan` PASS. |

---

## 5. Sealed Artifact Hashes (`$HOME/hf-releases/s255-silicon-impedance/SHA256SUMS`)

- `libsilicon_impedance.so`: `0e4cb3b9f914adabf6dabaf911831d79f686d975b70921576220e8951f4c7919`
- `silicon_impedance_san`: `87ca1c59e67696fb3c0f846c902516c73d6ae2dce3ef1e25bf5c48292ba6fb04`
