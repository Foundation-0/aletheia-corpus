# PREREG — `EXP-Q124` / `Track S255`

**Title:** Innate Silicon Roofline & Computational Impedance Metrology (`eta_hw` & `J/op`)
**Status:** `PREREG_LOCKED` (pre-execution; append-only ledger pin in `verification/AUDIT_LOG.md`)
**Date:** 2026-12-01 · **Author:** `qwen-code` (single autonomous agent, CPU-only metrology)
**Schema:** `aletheia.turn0_interpose.v1` · **Law-5 guard:** `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`
**Interpose pin:** `track-s255-silicon-impedance/INTERPOSE_Q124.json` (`12,283 B`; `pillars_hit 5/7`, `rag_available true`) — full SHA-256 recorded in the `PREREG-Q123-Q124-LOCKED` audit row.

---

## 1. Exact Definitions (Law-5 anti-smuggling)

- **Roofline time floor:** `T_roof = max(N_ops / P_peak, N_bytes / B_level)` where `P_peak` is the calibrated peak throughput (INT8 GOP/s or AVX2/FMA GFLOP/s) for the active instruction class and `B_level` is the calibrated bandwidth (GB/s) of the *residency level* (L1d / L2 / L3 / DRAM) that actually serves the working set. `N_ops` and `N_bytes` are counted exactly per primitive (no estimated FLOPs).
- **Dimensionless time-impedance:** `eta_hw = T_meas / T_roof >= 1`. `eta_hw == 1` is the innate silicon ceiling; `eta_hw > 1` measures interpreter / abstraction / layout overhead. Any measured `eta_hw < 1` is a *measurement bug* (mis-counted ops/bytes or wrong residency level) and fails closed (KG-4).
- **Energy per operation:** `J/op = E_meas / N_ops`.
  - **Primary (CPU):** RAPL energy counter delta `Δenergy_uj` from `/sys/class/powercap/intel-rapl:*/energy_uj` (package + core + uncore domains), sampled around the timed region, converted `J = ΔuJ × 1e-6`.
  - **Explicit fallback:** if RAPL is unreadable (permission-denied / absent / counter wrap uncorrectable), record `J/op = NULL_RAPL` and report a bounded envelope `E ≤ T_meas × P_TDP` (TDP from CPUID/`/sys`) — **never fabricate a joule value**. The fallback flag is logged per trial.
  - **GPU (RTX 3080 Laptop, `sm_86`, `8192 MiB`):** NVML `nvmlDeviceGetPowerUsage` (mW) integrated over the kernel wall-time, or `nvmlDeviceGetTotalEnergyConsumption` (mJ) delta when supported; `J/op_gpu = ΔE_mJ × 1e-3 / N_ops`. GPU paths are optional and only used for the P4/P5 GPU reference; all headline claims are CPU-side and fit the `8 GiB` VRAM / `31 GiB` RAM envelope.

## 2. Host Calibration (KG-0 prerequisite)

Calibrate the **local host** before any primitive runs. Prereg spec names a Ryzen-class host; the workstation ledger records an **Intel i9-11900H + AVX-512** — therefore the actual silicon is **CPUID-verified at runtime** and the roofline uses *measured* constants, never assumed vendor numbers. AVX2/FMA is the portable floor; AVX-512 paths are enabled only when CPUID confirms them.

- **Cache hierarchy:** L1d / L2 / L3 / DRAM **bandwidth** (GB/s, streaming read/write/triad kernels) and **latency** (ns, dependent pointer-chase at each residency size). Working-set sizes swept to locate each level's capacity ridge.
- **Compute peak:** AVX2/FMA FP32 GFLOP/s and INT8 dot-product GOP/s (`VPMADDUBSW`/`VPDPBUSD` when present), measured with unrolled, dependency-free kernels; scalar C11 peak for the baseline column.
- **Controls:** core pinning (`sched_setaffinity`), turbo/frequency variance suppressed by reporting the **median of >= 30 timed trials** with cold-cache flush between trials; CPUID model name, microcode, and RAPL domain list recorded verbatim in the calibration receipt.

## 3. Five Exact Primitives

| ID | Primitive | Working set / shapes | Implementations compared |
|---|---|---|---|
| **P1** | L2/L3-resident **INT8 matvec** | `M1..M6` shapes spanning **`86..660 KiB`** (L2→L3 residency band) | Python (stdlib + `ctypes`) vs **scalar C11** vs **AVX2 C11** |
| **P2** | **Bit-packed formal logic** (`AND`/`OR`/`XOR`/implication over packed bitvectors) | `uint64` words / **AVX2 SIMD** lanes | Python big-int loops vs `uint64` C11 vs AVX2 C11 |
| **P3** | **Exact-`Q` rational arithmetic** | `__int128` numerator/denominator (zero `Float`) | C11 `__int128` exact-Q vs Python `fractions.Fraction` |
| **P4** | **Sparse `ReLU^2` top-2/8 micro-MoE** vs dense MLP | expert/activation sweep to locate crossover **`N*`** | sparse top-2/8 routing vs dense; CPU + optional NVML GPU reference |
| **P5** | **Continuous `SOLG`/Physarum ODE step** (feeds `EXP-Q123` Arms B/D) | stiff relaxation step, exact-Q vs float reference | C11/AVX2 exact-Q integrator vs Python float reference |

Each primitive reports `N_ops`, `N_bytes`, residency level, `T_meas`, `T_roof`, `eta_hw`, and `J/op` (or `NULL_RAPL`), per implementation, as a frozen JSON row.

## 4. Falsifiable Hypotheses

- **H1 (interpreter impedance):** AVX2 C11 INT8 matvec in the L2/L3 band has `eta_hw ∈ [1, 3]`, while the Python implementation has `eta_hw >= 30`. **Falsified if** Python lands within `2×` of C11, or C11 `eta_hw > 5`.
- **H2 (memory-vs-compute switch):** as P1 shapes cross L2→L3→DRAM, `eta_hw` jumps in proportion to the calibrated `B_level` drop, and the arithmetic-intensity ridge point is predicted from §2 calibration within `20%`. **Falsified if** the ridge mis-predicts by `> 20%` or `eta_hw` is flat across residency levels.
- **H3 (exact-Q speed):** `__int128` exact-Q is `>= 10×` faster than `fractions.Fraction` at *identical exactness* (both zero-`Float`). **Falsified if** speedup `< 5×`.
- **H4 (sparse crossover & energy-time coupling):** sparse `ReLU^2` top-2/8 beats dense below a measurable, seed-stable crossover `N*` and loses above it; the `J/op` ordering tracks the `eta_hw` ordering across implementations. **Falsified if** no stable `N*` exists, or `J/op` and `eta_hw` orderings disagree on `>= 2` primitives.

## 5. R5 Negative / Adversarial Controls

- **Cold-cache flush:** `clflush`/large-buffer sweep between every timed trial; warm-vs-cold paired runs reported separately.
- **Volatile checksum sink:** every kernel writes its result into a `volatile uint64` global sink that is read back and asserted — **proving 0 dead-code elimination** (the compiler cannot elide the measured work).
- **Memory-vs-compute switch:** vary arithmetic intensity at *fixed* `N_bytes` and at *fixed* `N_ops` to isolate the bandwidth vs compute term of `T_roof`.
- **Shuffled-input null:** randomized operand order must leave `eta_hw`/`J/op` statistically unchanged (no data-dependent shortcut).

## 6. Kill-Gates

- **KG-0 (calibration):** CPUID + RAPL domain list recorded; calibration constants reproducible across `3× -I` within tolerance; residency ridges located.
- **KG-1 (sanitizers):** all C11 primitives built with **ASan + UBSan**, run with **`stderr == ""`** (zero sanitizer findings).
- **KG-2 (determinism):** **`3× -I` parity** — `python3 -I -B`, `-I -O -B`, `-I -B -W error` produce byte-identical result JSON.
- **KG-3 (artifact hygiene):** **`WEIGHTS=0` / `ELF=0` inside `expedition/`** — all compiled binaries and `.so` staged **only** under `$HOME/hf-releases/s255-silicon-impedance/`; source + JSON receipts remain in the track.
- **KG-4 (governance + sanity):** `audit-check --safety-scan` PASS, `SHA256SUMS` all OK, and **`eta_hw >= 1`** for every reported row (sub-roofline ⇒ fail-closed measurement bug).

## 7. Law-4 Novelty Baseline (`N0`)

Prior art, no novelty claimed for the metrology itself: **Williams, Waterman & Patterson (2009)** — Roofline model (CACM); **Horowitz (2014)** — ISSCC computing-energy table (`J/op` reference costs). Tag **`N0`** default; **`N1`** only if a *new exact operator* (not a re-measurement) emerges and passes blinded verification.

## 8. SOP-19 Interpose Transfer/Obstruction Table (exact from `INTERPOSE_Q124.json`)

`law5_guard = TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION` · `pillars_hit = 5/7` · `rag_available = true`.

| Pillar | Score | Hit | Matched primitives (terms ×count) | Required action | Repos | Transfer / Obstruction verdict |
|---|---|---|---|---|---|---|
| `architecture_silicon` | 5 | ✓ | `recurrent_loop_state_transport` (loop, loops ×2); `hardware_memory_sparsity` (bandwidth, cache, roofline ×3) | `AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION` | Moissanite-Labs/holosphere, silikernels, holoemit, silisense | **TRANSFER** — cache-hierarchy/roofline + AVX-512/PTX (S126) and host-contention (S128) operators calibrate P1/P2 directly. |
| `optimization_quantization` | 3 | ✓ | `convex_covering_packing` (packed ×1); `discrete_sign_pruning_mask` (bit-packed, sparse ×2) | `AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION` | Moissanite-Labs/siliquant, weft; S20b/S73/S86/S163 | **TRANSFER** — bit-packed INT8 (P2) and sparse `ReLU^2` MoE (P4) reuse SiliQuant packing/routing operators. |
| `pure_math_formal` | 2 | ✓ | `symbolic_analytic_verification` (differential equation ×1); `asymptotic_complexity_constructivity` (lower bound ×1) | `AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION` | Foundation-0/math0, quotient-lp-bounds, point-charges, incentre-lattices; S105/S161 | **TRANSFER (partial)** — exact-Q `__int128` (P3) + ODE lower-bound (P5); **obstruction:** no new formal theorem claimed (metrology only). |
| `verification_swarm` | 2 | ✓ | `eval_governance_efficiency` (cache, harness ×2) | `AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION` | Foundation-0/aletheia; S160; CS-08/09/12/26/27/28 | **TRANSFER** — `3× -I` harness + `audit-check` governance reused verbatim. |
| `bio_connectome` | 1 | ✓ | `physiological_biosignal_dynamics` (continuous-time ×1) | `AUDIT_EXACT_OPERATOR_TRANSFER_OR_OBSTRUCTION` | S102 MaleCNS, S162, S20c, cave-expedition | **OBSTRUCTION (weak)** — continuous-time ODE (P5) shares operator class; no connectome transfer claimed for silicon metrology. |
| `historical_heritage` | 0 | ✗ | — | `CONFIRM_NA_OR_CHECK_DEEPER_PRIMITIVE` | Foundation-0/bayt-al-hikma; S89-S92/S150/S162 | **N/A confirmed.** |
| `physical_engineering` | 0 | ✗ | — | `CONFIRM_NA_OR_CHECK_DEEPER_PRIMITIVE` | aska-physical/optifab, Foundation-0/point-charges; S153 | **N/A confirmed** — SOLG physics lives in `EXP-Q123`, not here. |

**RAG hits (top 6, all `gate_status = EXACT_OPERATOR_VERIFIED`):**

| Node | PPR score | RRF score |
|---|---|---|
| `track:track-s68-zero-cal-adaptive-blockh4-router-and-ptx` | 653/50000 | 117/638 |
| `track:track-s46-von-neumann-closure-energy-obstructions` | 4421/500000 | 123/713 |
| `track:track-s215-zobolt-margin-loop` | 5871/200000 | 165/988 |
| `track:track-s142-andean-khipu-and-amazonian-networks` | 8009/250000 | 1/6 |
| `tradition:T2_andean_amazonian_nonprose` | 7609/250000 | 4/25 |
| `repo:Moissanite-Labs/silisense` | 2023/500000 | 59/495 |

(Also present: `track-s21e-escher-metamorphosis-symmetry-bridge` 641/200000 · 83/725; `track-s52-aletheion-silicon-kernel-foundry` 359/200000 · 257/2989.)

## 9. Deliverables & Paths

- Source + frozen JSON receipts: `track-s255-silicon-impedance/` (relative to `expedition/`).
- Compiled binaries / `.so`: **`$HOME/hf-releases/s255-silicon-impedance/`** only (`WEIGHTS=0`/`ELF=0` in `expedition/`).
- Calibration + seal receipts: `scratch/`; audit row appended to `verification/AUDIT_LOG.md`; queue row in `cartography/EXPERIMENTATION_QUEUE.md`.
- Cross-track contract: P5 ODE step + calibrated `J/op`/`eta_hw` constants are consumed by `EXP-Q123` Arms B/D (energy-delay product).
