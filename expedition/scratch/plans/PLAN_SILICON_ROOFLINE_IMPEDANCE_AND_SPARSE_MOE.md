# Execution Plan: Silicon Roofline Calibration, Hardware Impedance Collapse & Cache-Pinned Sparse MoE

> **Status:** Stage-1 bare-metal C11 + AVX2/FMA single-core metrology and five computational primitives (`P1–P5`) completed, sanitizer-verified (`ASan + UBSan`, `rc=0`, empty `stderr`), and tested under three isolated Python modes (`11/11` checks ×3). Independent blinded code and tail-slice audits completed with **0 P0 / 0 P1 defects** (see Section 2 for full verification transparency).  
> **Related Trackers:** Cross-linked with `Moissanite-Labs/silisense#1` (Breakthrough Tracker) and `siliconcordat/loom#1` (L1 Hardware Program). Kernel shipping target: `Moissanite-Labs/silikernels`.

---

## 1. Objective & Physical Framing

High-level interpreted runtimes frequently operate `100×–25,000×` away from underlying silicon memory and compute ceilings, masking true algorithmic trade-offs behind interpreter dispatch overhead. Conversely, uncalibrated microbenchmarks often report impossible sub-roofline speedups due to dead-code elimination (DCE), cache-resident warm-loop artifacts, or mismatched accounting.

This program grounds our computational primitives directly in measured hardware rooflines via the **hardware impedance ratio**:

$$\eta_{\mathrm{hw}} = \frac{t_{\mathrm{measured}}}{\max(t_{\mathrm{compute}},\, t_{\mathrm{memory}})} \ge 1.0$$

Every kernel is bound by `volatile` anti-DCE sinks, SplitMix64 dependent checksums, 64-byte-aligned buffers, exact reference parity (`diff == 0` for integer/bitwise/exact-$\mathbb{Q}$; `<= 2.22e-16` for FP64 ODEs), and live negative controls.

---

## 2. Verified Baseline Measurements (Single-Core Intel i9-11900H)

**Test Host & Disclosures:** Intel Core i9-11900H pinned to core 0 (`L1d = 48 KiB`, `L2 = 1,280 KiB`, `L3 = 24 MiB`, host loadavg `1.73 → 2.18`). Hardware RAPL energy counters were kernel-unavailable on this host (`RAPL_UNAVAILABLE` → recorded honestly as `NULL_RAPL` with a `45 W` TDP analytical upper bound rather than fabricated Joules). Discrete RTX 3080 Laptop (`8,192 MiB`) was metadata-only in Stage 1.

### 2.1 Calibrated Single-Core Roofline (Median of 31 Trials)

| Hierarchy / Unit | Measured Bandwidth or Throughput | Pointer-Chase Latency |
|---|---:|---:|
| **L1d Cache** (`48 KiB`) | `284.90 GB/s` | `1.28 ns` |
| **L2 Cache** (`1,280 KiB`) | `147.79 GB/s` | `3.15 ns` |
| **L3 Cache** (`24 MiB`) | `57.13 GB/s` | `13.21 ns` |
| **DRAM** | `22.33 GB/s` | `112.43 ns` |
| **AVX2/FMA FP32** | `153.23 GFLOP/s` | — |
| **AVX2/FMA FP64** | `76.61 GFLOP/s` | — |
| **AVX2 INT32** | `76.62 GOP/s` | — |
| **AVX2 INT8-MAC** | `128.94 GOP/s` | — |
| **AVX2 Bitwise** | `3,676.97 Gbit-ops/s` | — |

### 2.2 Impedance Collapse Across Five Bare-Metal Primitives (`P1–P5`)

| Primitive | Workload & Exact Parity | Bare-Metal C11 AVX2 Result | Hardware Impedance ($\eta_{\mathrm{hw}}$) | Speedup vs. Baselines | Key Physical Insight |
|---|---|---|---:|---|---|
| **P1: `int8_t` Matvec** | `256×336`, `512×696`, `768×860`; bit-exact `diff = 0` | Monotonic L1d → DRAM sweep | `1.53×`, `1.42×`, `1.41×` (L1d→DRAM sweep `1.73→1.11×`) | `2,728.7×`, `3,198.8×`, `3,224.4×` vs Python (`\eta = 4,173–4,555×`); vs scalar C (`\eta = 22.45–22.89×`) | Collapses micro-model inference within `1.41×` of silicon ceiling; directly accelerates the 6-model CPU verification fleet. |
| **P2: Bit-Parallel 3-SAT** | `65,536` clauses × `128` vars (`256`-bit AVX2); `diff = 0` | `39.49 µs` (`212.4 clauses/ns`) | `2.89×` | `24,062×` vs Python full (`1,807×` vs short-circuit); `4.97×` vs `uint64_t` (`\eta = 14.33×`) | Saturates SIMD bitwise lanes for clause evaluation and local-search inner loops. |
| **P3: Exact-$\mathbb{Q}$ `__int128`** | Exact rational arithmetic (`0/64` mismatches vs Python `Fraction`, overflow guard `-4`) | `193.91 µs` vs `2,238.41 µs` Python `Fraction` | `15.02×` (scalar-op denominator note below) | `11.54×` vs Python `Fraction` (`\eta = 173.40×`) | Eliminates arbitrary-precision interpreter overhead for exact verification certificates while retaining overflow safety. |
| **P4: Sparse `ReLU²` Micro-MoE** | Top-2/8 experts vs dense `8d` (`B=1`, `d ∈ {32, 64, 128, 256, 512}`) | Speedups `3.38× / 3.58× / 3.86× / 6.47× / 4.78×`; **super-linear peak `6.47×` at `N* = 256`** | `>= 1.06×` | Exceeds naive `4×` FLOP ratio (`6.47×` vs `4.0×`) | Exact cache-cliff mechanism: dense `64·d²` B spills the `1,280 KiB` L2 at `d=143` (`4.19 MB` in L3 at `d=256`), whereas sparse top-2 `16·d²+32·d` B stays L2-pinned up to `d=286` (`1.06 MB` at `d=256`). Note: `B=1` reverses large-batch gather penalties. |
| **P5: SOLG RK4 + Physarum** | Bidirectional SAT ODE + conductance update (`err <= 2.22e-16`, `N ∈ {64, 256, 1024}`) | `2.97 / 3.40 / 5.58 ns/gate-step` (`336M / 294M / 179M gs/s`) | `2.85× / 3.25× / 5.34×` | `498× / 436× / 303×` vs Python | Provides real silicon calibration for analog/digital SOLG and Physarum solver timelines. |

### 2.3 Controls & Independent Blinded Audit Status (Full Transparency)

- **Negative Controls & Sanitizer Suite:**
  - 1-bit input perturbation checks: `5/5` primitives produce distinct SplitMix64 checksums (proving live computation, zero DCE).
  - Cache-flush control (`64 MiB` eviction): `6.56×` cold/warm separation (`96.0 µs` vs `14.6 µs`).
  - Physical roofline lower bound: `min(eta_hw) = 1.0604 >= 1.0` across all `39/39` benchmark rows.
  - `ASan + UBSan` (`-fno-sanitize-recover=all`): `rc = 0`, empty `stderr`.
  - Isolated Python tests (`-I -B`, `-I -O -B`, `-I -B -W error`): `11/11` PASS ×3, zero bare `assert`s.
- **Independent Blinded Audit + Targeted Tail-Slice Audit Status (`0` P0 / `0` P1 defects):**
  - **Primary blinded review:** All 4 technical areas (C11 soundness/anti-DCE, roofline physics/honesty, test suite & controls, report/verdict consistency) **PASS** with `0` P0 / `0` P1 defects; verified arithmetic of the `N*=256 / 6.47×` L2-pinned cache boundary, honest `NULL_RAPL` disclosure, and `min eta_hw = 1.0604`. Noted 1 minor P2 item: `P3` exact-$\mathbb{Q}$ op count (`265,916`) uses a deterministic loop-iteration op counter rather than a hardware PMC counter.
  - **Targeted tail-slice blinded review (completing coverage of the final ~600 lines of the C and benchmark driver files):** Confirmed P4 wrappers, full P5 SOLG RK4 (scalar + AVX2) + Physarum bounds, anti-DCE sinks, symmetric dense/sparse timing loops, and genuine negative controls (`0` P0 / `0` P1 defects). Returned `CONDITIONAL` solely on **2 minor P2 attestation items** in the benchmark driver JSON writer (a static ELF-hygiene boolean and a calibration boolean were emitted as literal `True` in the summary JSON rather than dynamically wired inside that script — though the standalone test suite separately executes the live ELF/hygiene scan and calibration raises on failure). Closing those 2 P2 items is Task A0 below!

---

## 3. Execution Plan: Local Pilot vs. Distributed Team Handoff

### Track A — Locally Piloted (Core Maintainers)

1. **A0. Close Minor P2 Audit Findings (Immediate Cleanup):**
   - Wire a live directory ELF/hygiene scan and live calibration status boolean directly into the benchmark driver's verdict emitter so every summary JSON attestation is dynamically derived (zero hardcoded booleans).
   - Annotate `P3` exact-$\mathbb{Q}$ denominator explicitly as `deterministic_scalar_ops` alongside wall-time ratio vs Python `Fraction`.
2. **A1. Production C11 AVX2 Kernels for the 6-Model CPU Verification Fleet (`Moissanite-Labs/silikernels`):**
   - Lift `P1` `int8_t` matvec + `P4` L2-pinned `ReLU²` top-2/8 micro-MoE into a clean, versioned shared library with pure-stdlib `ctypes` bindings, SHA-256 verification, and bit-exact (`diff == 0`) parity tests against all 6 CPU verification micro-models.
3. **A2. Local RTX 3080 Laptop (`sm_86`, `8 GiB`) NVML Roofline Companion:**
   - Extend the same anti-DCE + roofline-impedance discipline to Ampere `sm_86` PTX/CUDA kernels (`P1` DP4A INT8, `P2` warp-ballot 3-SAT, `P4` fused `ReLU²` micro-MoE, `P5` batched SOLG RK4) with live `100 Hz` NVML power/energy metrology (`nvml_avg_power_w`, `energy_j_per_tok`, `energy_wh_run`) under explicit single-loader memory/thermal guards.

### Track B — Team-Executable Elsewhere (Start Directly From This Issue!)

Distributed team members with access to other CPU/GPU hardware can run high-impact cross-architecture science **directly from this issue** without needing our local hardware:

1. **B1. Cross-Architecture Roofline & `N*` Cache-Cliff Sweep:**
   - **Target Hardware:** AMD Zen 4/5 (AVX-512), Intel Xeon Sapphire/Emerald Rapids (AVX-512 VNNI), Apple Silicon M2/M3/M4 (NEON / AMX), ARM Neoverse V2 (SVE2), and datacenter GPUs (L4 / A100 / H100 / B200).
   - **Scientific Hypothesis to Test:** Verify whether the super-linear sparse-vs-dense `ReLU²` micro-MoE speedup cliff tracks the exact analytical L2 capacity formula:
     $$d_{\mathrm{dense}}^{\star} = \left\lfloor \sqrt{\frac{C_{\mathrm{L2}}}{64}} \right\rfloor < N^{\star} \le d_{\mathrm{sparse}}^{\star} \approx \left\lfloor \sqrt{\frac{C_{\mathrm{L2}}}{16}} \right\rfloor$$
     across diverse L2 sizes (`512 KiB`, `1 MiB`, `2 MiB`, `4 MiB`, `16 MiB` shared L2) and batch sizes `B ∈ {1, 2, 4, 8, 16}` (explicitly mapping where batching flips the `B=1` advantage).
2. **B2. Physical Power & Energy Validation (RAPL + External Wattmeter):**
   - **Target:** Close the `NULL_RAPL` gap from our Stage-1 host by running the exact `P1–P5` benchmark suite on Linux machines with accessible `intel_rapl` / `amd_energy` sysfs counters AND/OR external AC/DC inline power meters, reporting measured `J/op` and Energy-Delay Product (`EDP`) vs TDP envelopes.
3. **B3. Hardware Performance Counter (`perf_event_open`) Binding:**
   - **Target:** Replace the synthetic scalar-op counter in `P3` (exact-$\mathbb{Q}$ `__int128`) and verify `P1–P5` instruction retirement, L1/L2/L3 cache miss rates, and IPC directly via Linux `perf` PMCs (`cycles`, `instructions`, `L1-dcache-load-misses`, `LLC-load-misses`).
4. **B4. Multi-Core Scaling & NUMA Contention Law:**
   - **Target:** Sweep `1 → 2 → 4 → 8 → all` physical cores on `P1`, `P2`, `P4`, and `P5` to map L3 bandwidth saturation and thread-pinning effects under realistic background OS contention (feeding `Moissanite-Labs/silisense`'s contention sentinel).

---

## 4. Acceptance Criteria & Reproducibility Contract

1. **Physical Feasibility Gate:** Every single benchmark row MUST satisfy $\eta_{\mathrm{hw}} \ge 1.0$ relative to hardware-calibrated rooflines measured on the same machine in the same run; any `< 1.0` reading automatically fails the benchmark (catching DCE or miscalibrated ceilings).
2. **Anti-DCE & Sanitizer Proof:** Every C/C++/CUDA kernel must feed a `volatile` checksum sink, pass `ASan + UBSan` (`-fno-sanitize-recover=all`, `rc=0`, empty `stderr`) on CPU or `compute-sanitizer` on GPU, and fail loudly on 1-bit input flip controls.
3. **Exact Parity:** `diff == 0` for `P1`, `P2`, `P3`; `<= 1e-12` (FP64) for `P5` vs scalar references.
4. **Honest Telemetry:** Unavailable power counters MUST report `NULL_RAPL` / `UNAVAILABLE` — never estimated or synthetic Joules masquerading as measurements. Every submission must include `ENV_RECEIPT.json` + `SHA256SUMS`.

---

## 5. Prior Art & Attribution

- Roofline performance modeling: Williams, Waterman & Patterson (2009), *Roofline: An Insightful Visual Performance Model for Multicore Architectures* (*CACM*).
- Bit-parallel SAT evaluation and SIMD vectorization: standard bit-slicing techniques in SAT/model-checking engines.
- Cache-aware sparse MoE execution and `ReLU²` sparsity: standard sparse MoE literature and recent `ReLU²` non-gated FFN architectures.
- **Novelty Scope:** Rigorous cross-primitive empirical metrology and exact cache-boundary (`N*`) characterization; engineering synthesis without unproven asymptotic claims.
