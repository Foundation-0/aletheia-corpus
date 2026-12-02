# Execution Plan: Physical CMOS `SOLG` Netlists, Noise-Tolerant Analog/FPGA SAT & Fluidic Back-Pressure Bench

> **Status:** Software ODE & bare-metal AVX2 calibration pillars completed and independently audited **`PASS` with `0` P0 / `0` P1 defects** (`60/60` 3-SAT solves up to `20%` CMOS mismatch + `0.05` thermal noise; `0/120` UNSAT false-SAT; `2.97–5.58 ns/gate-step` C11 AVX2 kernel; `7.62 → 3.63e-10` acoustic blind-trap back-pressure suppression). Ready for transistor-level SkyWater-130 / NGSPICE circuit simulation and physical FPGA / analog bench validation.  
> **Sibling Plans:** Formal Lean 4 resistance algebra & live theorem-proving counterpart posted in `Foundation-0/math0` (cross-link inserted upon creation); C11 AVX2 hardware roofline & impedance calibration posted in `Moissanite-Labs/silisense`.

---

## 1. Objective & Physical Hardware Motivation

Conventional digital hardware suffers extreme energy and memory-wall penalties when evaluating tightly coupled combinatorial constraints or routing through dead-end topologies. Physical dynamical substrates — **bidirectional Self-Organizing Logic Gates (`SOLG`)** in CMOS and **fluidic/resistive back-pressure networks** — offer intrinsic parallelism and analog fault tolerance, provided their real-world silicon non-idealities (process mismatch, thermal noise, parasitic capacitance, and power dissipation) are honestly characterized before tape-out or datacenter deployment.

**Hard Physics & Complexity Guardrail:** Single-commodity resistive/fluidic conservation solves OR-branch shortest paths and convex LPs, NOT non-local AND-coupled NP-complete problems. Active bidirectional feedback (`SOLG`) is required for coupled 3-SAT constraints, and we make **no `P = NP` claim** — our target is measured energy-per-solve (`J/solve`), time-to-solution under realistic CMOS variability, and clean physical fail-closed verification.

---

## 2. Verified Simulation & Silicon-Calibration Baseline

1. **Bidirectional `SOLG` ODE Robustness (Independently Audited `PASS`, `0` P0 / `0` P1):**
   - **Benchmark:** Planted 3-SAT at the hard clause-to-variable phase transition (`alpha = 4.26`), `N ∈ {10, 20, 30}`, Traversa–Di Ventra bidirectional ODE integrated via projected RK4 (planted assignment discarded prior to integration; fail-closed exact SAT verification on `sign(v)` at every step).
   - **CMOS Process Mismatch & Thermal Noise Grid:** Per-gate gain mismatch + per-clause resistor mismatch `delta ∈ {0%, 5%, 10%, 20%}` combined with Euler–Maruyama thermal noise `sigma ∈ {0, 0.01, 0.05}`.
   - **Result:** **`60/60` (`100%`) solve rate across all 12 locked mismatch/noise cells** (`NO_CLIFF_IN_GRID`). At maximum stress (`20%` mismatch + `0.05` thermal noise), `N=30` median integration steps increase smoothly by only **`+42.3%`** (`100.5 → 143.0`).
   - **Negative Controls:** `0/120` (`0.0%`) false-SAT on verified DPLL-UNSAT instances; inverted-feedback sign-flip control collapses to `0/60` (`0.0%`).
2. **Bare-Metal Digital Silicon Calibration (Independently Audited, `0` P0 / `0` P1):**
   - Single-core Intel i9-11900H C11 AVX2 implementation of `SOLG` RK4 + *Physarum* conductance achieves **`2.97 / 3.40 / 5.58 ns/gate-step`** (`336M / 294M / 179M gate-steps/s`, hardware impedance `2.85× / 3.25× / 5.34×`, FP64 parity `<= 2.22e-16`) for `N = 64 / 256 / 1,024`, giving an exact digital baseline that any analog/FPGA accelerator must beat on `J/solve` and wall latency.
3. **Acoustic & Resistive Back-Pressure Physics (Independently Audited `PASS`, `0` P0 / `0` P1):**
   - On `30` chaotic maze topologies (`V ∈ {80, 160, 300}`, `50–75%` dead ends), *Physarum* conductance erosion matches exact Dijkstra on `30/30` graphs (`max_rel_gap = 7.90e-10`, wasted dead-end flux `<= 2.45e-8`, exact-$\mathbb{Q}$ residual literally `0`), and a 1D leapfrog acoustic blind-trap PDE collapses trap-to-route flux ratio from **`7.62 → 3.63e-10`** (`p_trap → 1.0000`).
4. **Formal Resistance Backbone (Independently Audited `PASS`):**
   - `31` pure-`Init` Lean 4.36.0 theorems (`6` axiom-free, `25` `{propext}` only) formally certify series/parallel monotonicity, AND-branch back-pressure, and OR-branch Lyapunov descent over exact positive rationals.

---

## 3. Execution Plan: Local Pilot vs. Distributed Team Handoff

### Track A — Locally Piloted (Core Maintainers)

1. **A1. Unified `SOLG` Benchmark Driver Cleanup:**
   - Reconcile the minor P2 audit note separating the locked 12-cell grid (`900` runs) from extended mismatch/noise stress cells (`1,500` runs) via an explicit `--grid locked|extended` CLI flag with deterministic `SHA256SUMS`.
2. **A2. Digital-Baseline `N = 64..1,024` Calibration Envelope:**
   - Couple the verified C11 AVX2 `SOLG` kernel (`2.97–5.58 ns/gate-step`) with exact clause-evaluation parity to publish a reproducible wall-time and TDP-bounded digital reference curve against which every transistor/FPGA prototype is judged.
3. **A3. Formalized Stability & Parasitic Bounds Spec:**
   - Define the exact mathematical verification contract (voltage rail clamping, mismatch tolerance bounds, fail-closed digital SAT readout check, and zero-hallucination UNSAT timeout behavior) that hardware netlists must satisfy.

### Track B — Team-Executable Elsewhere (Start Directly From This Issue!)

Hardware engineers, analog IC designers, and FPGA/physical-bench collaborators can execute the following standalone work packages **directly from this issue**:

1. **B1. Open-Source Transistor-Level SkyWater-130 / NGSPICE `SOLG` Netlist (`130 nm` PDK):**
   - **Target:** Implement a single 3-literal bidirectional `SOLG` gate (voltage-controlled current sources / CMOS transconductors + analog `min`/argmin winner-take-all feedback + rail clamps) in the open **SkyWater `sky130`** PDK and simulate `N = 10` and `N = 20` 3-SAT circuits (`alpha = 4.26`) in **NGSPICE / Xyce**.
   - **Required Stress Sweep:** Monte Carlo process/mismatch corners (`TT/FF/SS/FS/SF`, `3σ` Pelgrom $V_{\mathrm{th}}$ mismatch), thermal noise (`trnoise`), parasitic interconnect capacitances, and exact transient power integration (`∫ V_DD · I_DD dt` → measured **`pJ/gate-step`** and **`nJ/solve`**).
   - **Required Negative Controls:** Same DPLL-UNSAT suite (`0` false-SAT) and inverted-feedback netlist (`0` accidental convergence).
2. **B2. Fixed-Point FPGA Prototype (`SOLG` & *Physarum* Accelerator):**
   - **Target:** Synthesize a pipelined fixed-point (Q4.12 / Q8.16) bidirectional `SOLG` and *Physarum* conductance engine in Verilog/SystemVerilog (open toolchain `Yosys`/`nextpnr` or Vivado/Quartus) for `N = 30..256` 3-SAT and `V = 80..1,024` routing graphs.
   - **Deliverable:** LUT/DSP/BRAM utilization, $F_{\max}$, measured board power (`W`), `ns/gate-step`, and `J/solve` directly compared against our verified `2.97 ns/gate-step` C11 AVX2 CPU baseline.
3. **B3. Discrete PCB / Analog Op-Amp & Fluidic Back-Pressure Bench Prototype:**
   - **Target:** Build a low-cost physical benchtop demonstrator: (a) a small `N = 6..10` analog `SOLG` board using commodity op-amps/analog switches with physical potentiometer mismatch injection and oscilloscope settling traces, and/or (b) a microfluidic / pneumatic blind-trap back-pressure rig validating the acoustic `p_trap → 1` flux-rejection dynamics on physical dead ends.
4. **B4. Datacenter-Scale Physical Co-Design Analysis (`aska-physical/optifab`):**
   - **Target:** Feed measured `sky130` `pJ/solve` and FPGA `W/M-gate-steps` numbers into the `optifab` datacenter plant model to identify the exact problem size $N$ and energy-efficiency crossover where dedicated analog/FPGA `SOLG` co-processors beat CPU/GPU CDCL and SIMD solvers.

---

## 4. Acceptance Criteria & Physical Verification Gates

1. **Fail-Closed Digital Readout Verifier:** Every analog, SPICE, or FPGA run MUST extract hard binary assignments `sign(v)` and verify all clauses via an independent exact checker (`0` false-SAT on UNSAT suites).
2. **Measured Energy — Zero Extrapolation Without Anchors:** SPICE runs must report direct `∫ V·I dt` transient energy; FPGA/PCB benches must report measured rail current/voltage (inline sense resistor or INA219/wattmeter) alongside the digital CPU reference.
3. **Full Corner & Mismatch Transparency:** Report failure cliffs honestly (exact `delta%` or bit-width where solve rate drops below `95%` or diverges), plus all netlists, seeds, and `SHA256SUMS`.

---

## 5. Prior Art & Attribution

- Bidirectional Self-Organizing Logic Gates (`SOLG`) & analog/digital memcomputing circuits: Traversa & Di Ventra (2017, *Chaos*); Di Ventra & Traversa (2018, *J. Appl. Phys.*).
- Open-source PDK & analog simulation: SkyWater `sky130` PDK (`Apache-2.0`), NGSPICE, Xyce.
- *Physarum* resistive/fluidic routing & acoustic back-pressure: Tero et al. (2007); classical transmission-line / acoustic stub reflection physics.
- **Novelty Scope:** End-to-end verified bridge from pure-`Init` Lean 4 resistance theorems and AVX2 silicon rooflines to open-PDK transistor netlists and physical benches; no unproven `P = NP` or asymptotic claims.
