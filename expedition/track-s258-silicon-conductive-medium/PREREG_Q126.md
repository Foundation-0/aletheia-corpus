# Preregistration: EXP-Q126 (Track S258) — Silicon as an Active Conductive Medium (4-Arm Unified Frontier)

- **Status:** `PREREG_LOCKED` (locked strictly prior to arm execution)
- **Date (UTC):** `2026-12-02T00:43:04Z`
- **Track / Experiment:** `Track S258` / `EXP-Q126`
- **SOP-19 Interposition Receipt:** `track-s258-silicon-conductive-medium/INTERPOSE_Q126.json` (`sha256: acee3b29c8350b3bdc710174a9d90f3cf45a48973e85b153a14d2dd4f69a2d50`)
- **Upstream Context (Read-Only):**
  - `Track S254` (`EXP-Q122`): Real group-disjoint micro-model datasets (`M5` Lean triage, `M6` harness oracle) under `$HOME/Projects/expedition/track-s254-aletheia-micromodels/`.
  - `Track S255` (`EXP-Q124`): Measured host silicon impedance cliffs on Intel Core i9-11900H (`L1d` `48 KiB` `284.90 GB/s` / `1.28 ns` -> `L2` `1.28 MiB` `147.79 GB/s` / `3.15 ns` -> `L3` `24 MiB` `57.13 GB/s` / `13.21 ns` -> `DRAM` `22.33 GB/s` / `112.43 ns`; `INT8-MAC` `128.94 GOP/s` vs AVX2 bitwise `3,676.97 Gbit-ops/s`, `28.5x` wider pipe; `P4` MoE cache-boundary crossover `N* = 256` peaking at `6.47x`; `P5` digital CPU SOLG `uJ/solve` baseline).
  - `Track S256` (`EXP-Q123`): Pure-`Init` Lean 4 series-parallel effective resistance theorems ($R_{\mathrm{par}} = (\sum R_k^{-1})^{-1} < R_{\mathrm{ser}} = \sum R_i$), bidirectional `SOLG` ODEs, and fluid/*Physarum* back-pressure routing.
  - `Track S257` (`EXP-Q125`, Stage-1 Sealed `3/3 PASS`): Arm 1 turbulent $p=3$ MoE routing (diagnostic: frozen training wall resistances $R_e$ over-compensated under train->test shift), Arm 2 series-parallel impedance quantization (`6/6 PASS`), and Arm 3 *Physarum* conductance-adaptive ES (`6/6 PASS`, `53%-69%` eval savings under strict `BudgetedObjective`).

---

## 1. SOP-19 Turn-0 Domain-Stripped Interposition (Law-5 Anti-Smuggling)

Running `portal_ingest_interpose.py` on the domain-stripped primitives for `EXP-Q126` (`INTERPOSE_Q126.json`, schema `aletheia.turn0_interpose.v1`, guard `TURN0_CANDIDATES_ONLY_REQUIRE_EXACT_OPERATOR_OR_OBSTRUCTION`) surfaced **`4/7` pillars hit** plus live `epistemic_rag.sqlite` verified operator matches:

1. **Architecture & Silicon (`architecture_silicon`, score `4` — `fast_transform_fourier_hadamard`, `recurrent_loop_state_transport`, `hardware_memory_sparsity`; archive nodes `Track S117`, `Track S123`, `Track S126`, `Track S128`; RAG hits `Track S52`, `Track S124`, `Track S15c`, `Track S186b`, `Track S155`):**
   - *Exact-operator transfer:* Hardware memory-hierarchy residency (`L1d`/`L2`/`__shared__` SRAM cliffs), SIMD register-resident LUT/bitwise kernels (`AVX2` `vpshufb` / XNOR-popcnt), `sm_86` PTX/CUDA on-chip relaxation, and strict host-contention control (`Track S128`).
   - *Obstruction guard:* Silicon speedups MUST be proven via live `CLOCK_MONOTONIC_RAW` / CUDA Event measurements paired with cold-cache / forced-HBM flush falsification controls (`R5`), never inferred from theoretical FLOP counts alone.
2. **Physical Engineering (`physical_engineering`, score `2` — `stochastic_diffusion_landscape_control`; archive nodes `Track S20a`, `Track S21d`, `Track S21h`):**
   - *Exact-operator transfer:* Nodal KCL conservation, Tellegen power balance, RC Lyapunov dissipation ($dE/dt \le 0$), Pelgrom MOSFET mismatch / $kT/C$ thermal noise sweeps, and damped fixed-point relaxation.
   - *Obstruction guard:* Physical circuit analogies ("impedance", "back-pressure", "conductance") carry ZERO evidential weight without explicit equations, exact-$\mathbb{Q}$ conservation/monotonicity checks, and matched empirical baselines.
3. **Optimization & Quantization (`optimization_quantization`, score `1` — `zeroth_order_evolution_perturbation`; archive nodes `Track S110`, `Track S111`, `Track S132`; RAG hit `Track S183b`):**
   - *Exact-operator transfer:* Zeroth-order anisotropic conductance-guided ES through non-differentiable discrete precision/SIMD-width cliffs under strict zero-unbudgeted-call accounting (`BudgetedObjective`).
   - *Obstruction guard:* Any reported optimization win MUST beat hardware-blind FLOP-proxy ES and isotropic ES at strictly identical total evaluation budgets (including initial `x0`), with spy-verified zero unbudgeted forward/timing calls.
4. **Verification & Swarm Governance (`verification_swarm`, score `1` — `eval_governance_efficiency`; archive nodes `Track S160`, `Track S168`, `Track S201`):**
   - *Exact-operator transfer:* `3x -I` parity, C11 ASan+UBSan (`stderr == ""`), exact-$\mathbb{Q}$ zero-shared-code oracles, programmatic JSON-to-report derivation, and blinded multi-architecture external verification.
5. **Unmatched Turn-0 Pillars (`bio_connectome`, `historical_heritage`, `pure_math_formal` — score `0` on stripped text):**
   - *SOP-16 & Law-5 compliance:* No spurious analogies are imported; `pure_math_formal` exact-$\mathbb{Q}$ proofs are enforced directly via each arm's rational oracle, and any historical-corpus interposition against `Foundation-0/bayt-al-hikma` or `Tracks S89-S90` during post-execution synthesis MUST obey `OWN_TERMS_FIRST` (exact operator or explicit obstruction only).

---

## 2. Law-4 Honest Novelty, Prior-Art Accounting & Scope Tags (`N0` Baseline)

All four arms default strictly to **`N0` (empirical characterization / hardware-physics synthesis)** until independent blinded verification confirms reproducible Pareto separation or non-trivial mechanism separation (`N1` upgrade requires full prior-art verification and zero unresolved `P0`/`P1` audit findings).

### Explicit Prior-Art Credit
- **Arm 1 (Bitwise Collapse & Dynamic Cascade):** Rastegari et al. (2016) XNOR-Net; Ma et al. (2024) BitNet b1.58; LUT-based `vpshufb` low-bit GEMM (e.g., T-MAC); early-exit neural cascades (Teerapittayanon et al. 2016 BranchyNet; Xin et al. 2020 DeeBERT); Williams-Waterman-Patterson (2009) roofline model; `Track S255` & `Track S256` series-parallel variance theorems.
- **Arm 2 (HIL *Physarum* Conductance-ES):** Nesterov & Spokoiny (2017) derivative-free optimization; Salimans et al. (2017) ES; hardware-aware latency-in-the-loop NAS (Tan et al. 2019 MnasNet; Cai et al. 2019 ProxylessNAS); Tero et al. (2007) & Bonifaci et al. (2012) *Physarum* conductance dynamics; `Track S257` Arm 3.
- **Arm 3 (Tile-Boundary Turbulent MoE):** Shazeer et al. (2017) sparsely gated MoE; Lepikhin et al. (2020) GShard; Fedus et al. (2021) Switch Transformer; DeepSeek-V3 (2024) auxiliary-free `router_bias`; MegaBlocks / tiled sparse MoE GEMMs; `Track S255` P4 & `Track S257` Arm 1.
- **Arm 4 (CMOS SOLG & SRAM-Pinned Kirchhoff):** Kirchhoff (1845) nodal current law; Tellegen (1952) power conservation; Pelgrom et al. (1989) MOSFET mismatch scaling; Traversa & Di Ventra (2015, 2017) MemComputing Self-Organizing Logic Gates (`SOLG`); open SkyWater 130nm PDK (`SKY130`); CUDA on-chip `__shared__` tiled iterative PDE/graph solvers.

### Scope & Oracle Class Tags
- `exact`: Pure `fractions.Fraction` / arbitrary-precision `int` rational theorem oracles (zero `float`, zero tolerance approximations).
- `sampled`: Multi-seed held-out empirical benchmarks (train-only calibration, zero test leakage) and repeated wall-clock microbenchmarks (`CLOCK_MONOTONIC_RAW` `31`-trial medians; CUDA Event timings; NVML power sampling).
- `anchor`: Calibrated host silicon hierarchy specs (`i9-11900H` `L1d/L2/L3/DRAM`, `RTX 3080 sm_86` `48 KiB __shared__`) and SkyWater-130 MOSFET reference parameters (`Vth = 0.45 V`, `VDD = 1.8 V`).
- **Simulator / Compiler Honesty:** If `ngspice` or `nvcc` is unavailable on the host, Arm 4 MUST explicitly emit `SPICE_BINARY_UNAVAILABLE` and/or `NVCC_UNAVAILABLE` in its JSON verdict and report — never fabricate tool output.

---

## 3. Hardware Resource Serialization, Isolation & Hygiene Guard (`K-06` / `SOP-20`)

Host envelope: `31 GiB` system RAM, Intel Core `i9-11900H`, `8 GiB` VRAM `RTX 3080 Laptop` (`sm_86`). To eliminate cross-arm thermal/cache/memory contention during 4-arm parallel execution:

| Arm | Directory (`track-s258-silicon-conductive-medium/`) | Binary Staging (`$HOME/hf-releases/s258-silicon-conductive-medium/`) | Compute / Core Pinning | Memory Cap |
|---|---|---|---|---|
| **Arm 1** | `arm1_bitwise_cascade/` | `arm1/` (`libbitwise_cascade.so`, `bitwise_cascade_san`, `SHA256SUMS`) | CPU-only (`CUDA_VISIBLE_DEVICES=""`), **Core 0** (`taskset -c 0` / `sched_setaffinity(0, {0})`) | `< 400 MiB` RAM |
| **Arm 2** | `arm2_hil_physarum/` | `arm2/` (`libhil_silicon.so`, `hil_silicon_san`, `SHA256SUMS`) | CPU-only (`CUDA_VISIBLE_DEVICES=""`), **Core 1** (`sched_setaffinity(0, {1})`) | `< 400 MiB` RAM |
| **Arm 3** | `arm3_tile_moe/` | `arm3/` (`libtile_moe.so`, `tile_moe_san`, `SHA256SUMS`) | CPU-only (`CUDA_VISIBLE_DEVICES=""`), **Core 2** (`sched_setaffinity(0, {2})`) | `< 400 MiB` RAM |
| **Arm 4** | `arm4_spice_sram/` | `arm4/` (`cmos_solg_physics` + `_san`, `sram_kirchhoff_bench`, `SHA256SUMS`) | **SOLE RTX 3080 (`sm_86`) GPU user** (Part 4B raw `nvcc -O3 -arch=sm_86`, ZERO multi-GB PyTorch loads!) + CPU Core >=3 for Part 4A | `< 50 MiB` VRAM, `< 400 MiB` RAM |

### Mandatory Guard & Hygiene Enforcement
1. **GPU Guard (`K-06`):** Every GPU execution in Arm 4 MUST run exclusively through:
   `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 6 --require-gpu-idle --timeout-seconds 60 -- <binary>`
   Post-run checks MUST confirm `nvidia-smi` used memory `< 50 MiB` and zero residual GPU processes. Any NVML power monitor MUST synchronize via a `threading.Lock` and confirm `not thread.is_alive()` before calling `nvmlShutdown()`.
2. **Zero Binaries / Zero Artifacts in `expedition/` (`WEIGHTS=0`, `ELF=0`):** Zero `.so`, ELF executables, `.pyc`, `.npy`, `.npz`, `.pt`, or `.safetensors` files anywhere inside `$HOME/Projects/expedition/track-s258-silicon-conductive-medium/`. All compiled shared objects and sanitizer binaries reside strictly under `$HOME/hf-releases/s258-silicon-conductive-medium/arm{1..4}/` with `SHA256SUMS`.
3. **Read-Only Upstream Trees:** `track-s254-aletheia-micromodels/`, `track-s255-silicon-impedance/`, `track-s256-resistance-solg-lean/`, and `track-s257-resistance-model-opt/` are strictly read-only.
4. **C11 Build & Sanitizer Parity:** Every C11 kernel compiles cleanly with `-O3 -mavx2 -mbmi2 -mfma -Wall -Wextra -Werror` AND a dedicated sanitizer test binary with `-O1 -g -fsanitize=address,undefined -fno-sanitize-recover=all` verified at `rc == 0`, `stderr == ""` under `ASAN_OPTIONS`/`UBSAN_OPTIONS`.

---

## 4. Detailed Four-Arm Experimental Specification

### Arm 1 (`arm1_bitwise_cascade`) — Series-Parallel Bitwise Kernel Collapse & Dynamic `L1d -> L2 -> L3` Token Cascade
- **Core Hypothesis:** Retaining the ~15% serial spine (`embed`/input projection, residual norms, classifier head) at crisp `INT8/FP32` while collapsing the ~85% parallel branch banks to AVX2 1-bit XNOR-`__builtin_popcountll` and 2-bit `vpshufb` 16-entry nibble LUT kernels pinned inside `L1d`/`L2`, coupled with a dynamic reflected-back-pressure impedance cascade (`Tier 0: L1d <= 44 KiB` -> `Tier 1: L2 <= 1 MiB` -> `Tier 2: L2/L3 INT8`), yields strict latency-accuracy Pareto dominance over uniform `INT8` and uniform `2-bit` baselines on real silicon.
- **Deliverables:** `bitwise_cascade.c`, `exact_q_cascade_oracle.py`, `run_arm1_bitwise_cascade.py`, `test_arm1_bitwise_cascade.py`, `ARM1_RESULTS.json`, `ARM1_VERDICT.json`, `ARM1_REPORT.md`.
- **Exact-$\mathbb{Q}$ Oracle (`exact_q_cascade_oracle.py`):** Pure `fractions.Fraction`/`int` verification of: (i) series-parallel quantization variance dilution ($R_{\mathrm{par}} < R_{\mathrm{ser}}$), (ii) expected impedance-ladder latency $\mathbb{E}[T_{\mathrm{cascade}}] < T_{\mathrm{tier2}}$ as a function of exit fraction $\alpha$ and ordered tier impedances $Z_0 < Z_1 < Z_2$, and (iii) exact bit-packing lossless round-trip.
- **Matched Benchmarks:** Real held-out `Track S254` benchmark (`3 seeds: [42, 137, 2026]`, train-only calibration of back-pressure exit thresholds — ZERO test leakage; `31`-trial `CLOCK_MONOTONIC_RAW` `p50`/`p99`/`mean` ns/tok; scalar C11 reference `diff == 0`):
  - `B0_uniform_int8`: All layers `INT8`.
  - `B1_uniform_2bit`: Uniform `2-bit` everywhere including serial spine.
  - `M_sp_bitwise`: Series-parallel collapse (`INT8` serial spine + AVX2 `1-bit`/`2-bit` `vpshufb` parallel banks pinned in `L1d`/`L2`).
  - `M_active_cascade`: Dynamic `L1d` bitwise core -> `L2` 2-bit specialist -> `INT8` full residual routed by live reflected back-pressure (threshold Pareto sweep, working-set bytes, tier exit fractions, F1/Acc, roofline $\eta$).
- **Mandatory R5 Falsification Controls (real execution, domain-valid):**
  1. `R5_spine_1bit_collapse`: Quantize serial spine to `1-bit` while keeping parallel branches `INT8` (exact inverse of theorem) -> MUST degrade held-out F1 severely vs `M_sp_bitwise`.
  2. `R5_random_cascade_exit`: Exit tokens to `L1d` randomly at the EXACT SAME exit fraction as `M_active_cascade` -> MUST underperform `M_active_cascade` on held-out F1 at matched speed.
  3. `R5_cold_cache_flush`: Flush LLC before measurement -> MUST increase latency, confirming physical `L1d`/`L2` cache residency.

### Arm 2 (`arm2_hil_physarum`) — Hardware-in-the-Loop (HIL) *Physarum* Conductance-ES Through Real Silicon Cliffs
- **Core Hypothesis:** Zeroth-order *Physarum* Conductance-ES optimizing `Task_NLL + lambda * Real_Measured_Silicon_ns` directly against live C11 AVX2 `CLOCK_MONOTONIC_RAW` nanoseconds over continuous weights + discrete hardware knobs (per-block precision `{INT8, 4-bit, 2-bit LUT, 1-bit XNOR}` and active SIMD channel widths crossing the `48 KiB L1d` cliff and `256`-bit AVX2 boundaries) autonomously discovers `L1d`-pinned, SIMD-aligned Pareto optima without encoding `48 KiB` in the loss, beating FLOP-proxy ES and isotropic ES at strictly identical evaluation budgets.
- **Deliverables:** `hil_silicon_engine.c`, `exact_q_hil_oracle.py`, `run_arm2_hil_physarum.py`, `test_arm2_hil_physarum.py`, `ARM2_RESULTS.json`, `ARM2_VERDICT.json`, `ARM2_REPORT.md`.
- **Exact-$\mathbb{Q}$ Oracle (`exact_q_hil_oracle.py`):** Pure `fractions.Fraction`/`int` verification of: (i) the non-convex Pareto cache-cliff theorem (explicit discrete landscape where linear FLOP-proxy selects a strictly slower Pareto-dominated point outside `L1d` while the impedance-aware objective selects the exact Pareto optimum inside `L1d`), and (ii) exact `BudgetedObjective` conservation/trace identities.
- **Matched Benchmarks:** Real held-out `Track S254` task (`5 seeds: [42, 137, 2026, 777, 999]`; train split for HIL optimization, strictly held-out test split for final NLL/F1 & real silicon `ns`; strict `BudgetedObjective` counting 100% of forward + timing evaluations including `x0`, verified by spy counter `raw_calls == sum(budgeted_calls)`; C11 AVX2 <-> scalar `diff == 0`):
  - `B0_uniform_int8`: Unoptimized uniform `INT8` baseline.
  - `B1_flop_proxy_es`: Optimizes `Task_NLL + lambda * Theoretical_FLOPs` (hardware-blind), evaluated on REAL C11 silicon `ns`.
  - `B2_hil_isotropic_es`: Isotropic ES optimizing `Task_NLL + lambda * Real_Measured_Silicon_ns` under identical eval budget.
  - `M_hil_physarum_es`: HIL *Physarum* Conductance-ES with adaptive conductance $D_i$ + reflected acoustic back-pressure on real `ns` spikes / `L1d` cliff crossings.
- **Mandatory R5 Falsification Controls:**
  1. `R5_inverted_conductance`: Perturbation sampling proportional to $1/D_i$ -> MUST degrade composite objective $J$ and real silicon latency vs `M_hil_physarum_es`.
  2. `R5_shuffled_latency`: Replace live `CLOCK_MONOTONIC_RAW` `ns` with matched-distribution random noise -> optimizer MUST fail to discover real `L1d` pinning / real hardware speedup.

### Arm 3 (`arm3_tile_moe`) — Instantaneous Hardware Tile-Boundary Turbulent Back-Pressure MoE on Live Silicon
- **Core Hypothesis:** Replacing `EXP-Q125` Arm 1's frozen training wall resistances with **Instantaneous Hardware Tile-Boundary Turbulent Back-Pressure (`M_inst_tile_p3`)** — combining attractive fill conductance for partial SIMD tiles up to $B_{\mathrm{tile}}$ with a sharp turbulent $p=3$ reflected wall at tile-overflow boundaries ($c_e \ge \mathrm{cap}_{\mathrm{tile}}$) computed strictly from instantaneous live microbatch counts — eliminates distribution-shift over-compensation, cuts executed SIMD tile waves and real C11 AVX2 `ns/token`, and requires ZERO frozen walls, ZERO auxiliary loss, and ZERO manual `router_bias` step-size.
- **Deliverables:** `tile_moe_kernel.c`, `exact_q_tile_oracle.py`, `run_arm3_tile_moe.py`, `test_arm3_tile_moe.py`, `ARM3_RESULTS.json`, `ARM3_VERDICT.json`, `ARM3_REPORT.md`.
- **Exact-$\mathbb{Q}$ Oracle (`exact_q_tile_oracle.py`):** Pure `fractions.Fraction`/`int` theorem & verification of **Tile-Wave Packing Energy**: for $B$ tokens, $E$ experts, top-$k$ routing, and SIMD tile width $B_{\mathrm{tile}}$, total executed tile waves $W = \sum_e \lceil c_e / B_{\mathrm{tile}} \rceil$ is minimized when $\max_e c_e - \min_e c_e \le B_{\mathrm{tile}}$ and strictly decreases under instantaneous tile-overflow turbulent redirection.
- **Matched Benchmarks:** Real AVX2 tiled top-2 `ReLU^2` MoE kernel ($E = 8$ and $E = 16$, $d = 256$ cache-optimal $N^\star = 256$, $B_{\mathrm{tile}} \in \{8, 16\}$, `31`-trial median `ns/batch` & `ns/token`, executed SIMD tiles, wasted tile slots; scalar parity `max_abs_err < 1e-5` FP32 / `diff == 0` INT8). Evaluated across `3 seeds: [42, 137, 2026]` (matched param count, identical splits, ZERO test leakage) on **3 shift regimes**:
  - (a) Real `M6` dataset split (train -> test natural shift),
  - (b) Skewed Zipf train -> Uniform test (exact regime breaking frozen $p=3$ in `EXP-Q125` Arm 1),
  - (c) Uniform train -> Skewed Burst test (reverse test-time congestion shift).
  - Five matched routers: `B0_softmax_naive`, `B1_softmax_aux`, `B2_router_bias`, `B3_frozen_p3`, and `M_inst_tile_p3`.
- **Mandatory R5 Falsification Controls:**
  1. `R5_inverted_tile_pressure`: Flip overflow wall sign (`+` instead of `-`) -> MUST inflate executed SIMD tile waves, worsen real C11 `ns/token`, and collapse active experts.
  2. `R5_shuffled_labels`: Shuffle training labels -> held-out test F1 MUST collapse to chance.

### Arm 4 (`arm4_spice_sram`) — Physical Silicon Beyond Von Neumann (SkyWater-130 CMOS SOLG Circuit Physics + RTX 3080 SRAM-Pinned Kirchhoff/*Physarum* Kernel)
- **Core Hypothesis:**
  - **Part 4A (Transistor-Level CMOS `SOLG` + *Physarum* Circuit Physics):** A SkyWater-130-calibrated bidirectional CMOS `SOLG` 3-SAT clause with adaptive resistive/*Physarum* feedback settles in nanoseconds at `pJ/solve` energy ($\int V_{DD} I_{DD}(t)\,dt$), orders of magnitude below Von Neumann digital CPU `uJ/solve` (`EXP-Q124` P5), with quantified Pelgrom $V_{\mathrm{th}}$ mismatch (`0%..20%`) and $kT/C$ thermal-noise robustness cliffs.
  - **Part 4B (RTX 3080 `__shared__` SRAM-Pinned Kirchhoff/*Physarum* Kernel):** Pinning node potentials $V$, conductances $D$, and sparse adjacency inside on-chip `__shared__` SRAM (~10 TB/s) for $T \in \{64, 256\}$ relaxation iterations with `__syncthreads()` eliminates $T$-fold HBM traffic below the `48 KiB` `__shared__` cliff, yielding real wall-clock CUDA Event speedup and NVML `mJ/solve` reduction over HBM-global iteration (`B0_hbm_global`) at exact numerical parity (`max_abs_err < 1e-5`).
- **Deliverables:** `solg_physarum_sky130.sp`, `cmos_solg_physics.c`, `sram_kirchhoff_bench.cu`, `exact_q_circuit_oracle.py`, `run_arm4_spice_sram.py`, `test_arm4_spice_sram.py`, `ARM4_RESULTS.json`, `ARM4_VERDICT.json`, `ARM4_REPORT.md`.
- **Exact-$\mathbb{Q}$ Oracle (`exact_q_circuit_oracle.py`):** Pure `fractions.Fraction`/`int` verification of KCL nodal current conservation ($\sum I_{\mathrm{node}} = 0$), Tellegen power balance ($\sum V_e I_e = V_s I_s$), RC dissipation monotonicity ($dE/dt \le 0$), and $T$-fold SRAM-vs-HBM memory-traffic reduction ratio.
- **Matched Controls & Honest Mode Tagging:**
  - Part 4A: Run live `ngspice` `.tran` if installed (`mode = NGSPICE_LIVE`); if absent, explicitly log `SPICE_BINARY_UNAVAILABLE` (Law 4), verify standalone `solg_physarum_sky130.sp` netlist syntax, and execute physical C11 MOSFET nodal-KCL + parasitic-$C_{\mathrm{node}}$ Shichman-Hodges/EKV DAE (`cmos_solg_physics.c`) with Pelgrom mismatch (`0%..20%`), $kT/C$ noise, and $\int V_{DD} I_{DD}(t)\,dt$ energy integration vs `EXP-Q124` P5.
  - Part 4B: Compile raw CUDA `nvcc -O3 -arch=sm_86` (`<50 MiB` VRAM, guarded by `host_resource_guard.py`) comparing `B0_hbm_global` vs `M_sram_pinned` across working sets below and above `48 KiB` `__shared__`, logging CUDA Event time, NVML power/`mJ/solve`, and `max_abs_err < 1e-5` vs HBM & CPU scalar reference (if `nvcc` is absent, explicitly log `NVCC_UNAVAILABLE` and run matched C11 AVX2 `L1d`-pinned vs DRAM-flushed Kirchhoff fallback).
- **Mandatory R5 Falsification Controls:**
  1. `R5_unsat_zero_false_sat`: Planted UNSAT 3-SAT instances -> `0%` false-SAT.
  2. `R5_vdd_zero_no_solve`: $V_{DD} = 0\ \mathrm{V}$ -> zero solve rate & zero dissipated supply energy.
  3. `R5_hbm_forced_flush`: Force global-HBM round-trip flush on every step inside the SRAM kernel -> MUST abolish the SRAM speedup, proving physical on-chip SRAM residency drives the gain.

---

## 5. Locked Kill Gates (`KG-0..KG-6` — Strictly Programmatic, Zero Hardcoded Booleans)

Every arm's `ARM{k}_VERDICT.json` and `ARM{k}_REPORT.md` MUST be generated 100% programmatically from `ARM{k}_RESULTS.json` with zero hardcoded pass booleans and zero hand-copied prose numbers.

- **`KG-0` (Engineering Integrity, Parity, Sanitizer & Hygiene Gate):**
  1. `0` bare `assert` statements across all arm Python files; `3x -I` parity (`-I -B`, `-I -O -B`, `-I -B -W error`) PASS on all 4 arm test suites.
  2. C11 AVX2 <-> scalar reference parity (`diff == 0` exact for integer/bitwise kernels; `max_abs_err < 1e-5` for FP32/GPU kernels) AND C11 ASan+UBSan (`-fsanitize=address,undefined -fno-sanitize-recover=all`, `rc == 0`, `stderr == ""`) PASS across all 4 arms.
  3. Zero `.so`/ELF/weights/`.pyc`/`.npy`/`.npz`/`.pt` inside `$HOME/Projects/expedition/`; all binaries + `SHA256SUMS` strictly under `$HOME/hf-releases/s258-silicon-conductive-medium/arm{1..4}/`.
  4. `aletheia audit-check <arm_dir> --safety-scan --include-host-hygiene` PASS (`0` findings).
  5. Arm 2 spy verification confirms `raw_calls == sum(budgeted_calls)` (`0` unbudgeted evals). Arm 4 GPU runs strictly wrapped via `host_resource_guard.py` with `nvidia-smi < 50 MiB` post-exit and locked/joined NVML teardown.
- **`KG-1` (Exact-$\mathbb{Q}$ Oracle Gate):** All four pure-`fractions.Fraction`/`int` oracles (`exact_q_cascade_oracle.py`, `exact_q_hil_oracle.py`, `exact_q_tile_oracle.py`, `exact_q_circuit_oracle.py`) pass with zero floating-point operations.
- **`KG-2` (Arm 1 — Bitwise Collapse & Dynamic Cascade Gate):** `M_sp_bitwise` beats `B1_uniform_2bit` on held-out F1 and beats `B0_uniform_int8` on real `ns/tok`; `M_active_cascade` improves Pareto latency-F1 over `B0_uniform_int8` and beats `R5_random_cascade_exit` at matched exit fraction; `R5_spine_1bit_collapse` degrades F1 and `R5_cold_cache_flush` degrades latency.
- **`KG-3` (Arm 2 — HIL *Physarum* Conductance-ES Gate):** Across 5 seeds under strictly identical `BudgetedObjective`, `M_hil_physarum_es` improves real silicon composite $J$ / Pareto latency-loss vs `B1_flop_proxy_es` and improves objective or eval efficiency vs `B2_hil_isotropic_es`; autonomously discovers `L1d`-pinned / SIMD-aligned configs without `48 KiB` hardcoded in the loss; `R5_inverted_conductance` and `R5_shuffled_latency` fail as predicted.
- **`KG-4` (Arm 3 — Instantaneous Tile-Boundary MoE Gate):** Across 3 seeds and all 3 shift regimes (`M6`, Zipf->Uniform, Uniform->Burst), `M_inst_tile_p3` resolves `B3_frozen_p3` shift over-compensation (`teCV` and Test F1) while reducing executed SIMD tile waves and real C11 AVX2 `ns/token` vs straggler/naive baselines with zero aux loss and zero frozen walls; `R5_inverted_tile_pressure` inflates tile waves/`ns` and `R5_shuffled_labels` collapses F1 to chance.
- **`KG-5` (Arm 4 — CMOS SOLG & RTX 3080 SRAM Kirchhoff Gate):** Valid `solg_physarum_sky130.sp` + honest simulator mode tag (`NGSPICE_LIVE` or `SPICE_BINARY_UNAVAILABLE`), real `ns` settling & `pJ/solve` integration + Pelgrom/$kT/C$ sweep, `R5_unsat_zero_false_sat` (`0%` false-SAT) & `R5_vdd_zero_no_solve` PASS; Part 4B achieves real `M_sram_pinned` speedup & NVML `mJ/solve` reduction below `48 KiB`, maps the `48 KiB` cliff crossover, satisfies `max_abs_err < 1e-5` parity, and passes `R5_hbm_forced_flush` (or logs honest `NVCC_UNAVAILABLE` fallback).
- **`KG-6` (Independent Multi-Architecture Blinded Audit & Honest Verdict Gate):** Stage-1 seal requires blinded external verification (`SOP-11`, H4-compliant non-monoculture routing) returning `0 P0 / 0 P1` findings across all arms. Any arm failing a primary hypothesis gate while passing `KG-0` & `KG-1` is logged honestly as `PARTIAL` or `NULL_RESULT` without post-hoc threshold adjustment.
