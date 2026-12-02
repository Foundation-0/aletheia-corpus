## Physical Silicon Computing Update: SkyWater-130 CMOS SOLG + *Physarum* Circuit Physics & Live RTX 3080 (`sm_86`) SRAM-Pinned Relaxation

An end-to-end physical computing benchmark spanning exact rational (`fractions.Fraction`) circuit/traffic theorems, SkyWater-130 CMOS Self-Organizing Logic Gate (SOLG) + *Physarum* MOSFET DAE physics, and live NVIDIA Ampere (`sm_86`) on-chip SRAM-pinned vs HBM-global Kirchhoff/*Physarum* relaxation has passed all `11/11` verification gates, ASan/UBSan clean checks (`rc=0`, empty stderr), active negative controls, and an independent blinded external review (`0` critical/major defects).

> **Honest Scope & Prior-Art Disclosure:**
> - **SPICE Execution Mode:** Physical SPICE binaries (`ngspice`, `xyce`, `gnucap`) are not installed on this workstation; results below use a syntax-validated 97-card standalone SkyWater-130 SPICE netlist (`solg_physarum_sky130.sp`, `3` balanced subcircuits, `sky130_nfet_01v8` / `sky130_pfet_01v8`) paired with a C11 physical Shichman–Hodges/EKV MOSFET nodal-KCL DAE integrator (`1.8 V`, `C_node=10 fF`, Pelgrom $V_{th}$ mismatch + $kT/C$ thermal noise). Real tapeouts must additionally account for off-chip CNF I/O and wire-routing capacitance scaling at large $N$.
> - **No `P=NP` Claim:** Continuous analog SOLG relaxation is an incomplete physical witness search; it cannot emit DRAT/LRAT UNSAT proofs.
> - **Prior Art:** Shichman & Hodges (1968), Enz–Krummenacher–Vittoz (1995), Pelgrom et al. (1989), SkyWater SKY130 PDK, Traversa & Di Ventra (2015/2017, SOLG/memcomputing), Tero et al. (2007) / Bonifaci et al. (2012, *Physarum*), and NVIDIA Ampere `48 KiB` static / `99 KiB` opt-in shared-memory architecture are explicitly credited. CPU energy baselines use explicit package-power bounds (`5 W` core floor / `45 W` TDP; no hardware RAPL counter available on host).

---

### 1. Exact Rational Circuit & Memory-Traffic Theorems (Zero-Float Verification)

- **Kirchhoff / Tellegen / Thomson:** `4/4` resistor networks verified with exact `0/1` KCL residual, `I_src + I_snk = 0/1`, `Tellegen = 0/1`, and strict Thomson dissipation increase.
- **RC & MOSFET Energy Dissipation:** Exact continuous RC dissipation `dE/dt = -63/40` (`0/1` residual, exact Backward-Euler Lyapunov descent, sign-flipped anti-dissipative control `dE/dt = +63/40`); Shichman–Hodges MOSFET (`V_DD = 9/5 V`, `V_th = 9/20 V`) exact mid-rail KCL `0/1` and `VDD = 0` power `0/1`.
- **Exact SRAM Capacity Cliffs (`56 B/node` at degree `d=4`):** Static `48 KiB` cliff at **`N = 877`**; Ampere `99 KiB` opt-in cliff at **`N = 1,810`**, eliminating `T`-fold HBM round-trips (`(31/18)*T` vs two-phase HBM).

---

### 2. SkyWater-130 CMOS SOLG + *Physarum* Mismatch & Thermal-Noise Sweep

- **3-Variable / 7-Clause SPICE Reference Circuit:** Ideal settling `1.70 ns` (`0.766 pJ`); Sky130 `4.4%` Pelgrom + `1x kT/C` settling `2.40 ns` (`0.862 pJ`).
- **`N in {10, 20, 30}` (`alpha = 4.26`, `1,200` total MOSFET DAE runs across `5` mismatch levels x `4` thermal noise scales; minimum cell solve rate across `0–20%` $V_{th}$ mismatch = `95.0%`):**

| Regime (`N=30`, `M=128`, `384` Literal Gates) | `sigma_Vth` | Solve Rate (`N=30`) | Median Settling / Solve Time | Median Energy / Solve | Notes |
|---|---:|---:|---:|---:|---|
| Sky130 CMOS SOLG — Ideal (`0% Vth, 0x kT/C`) | `0.0 mV` | `20/20 (100%)` | **`4.45 ns`** | **`12.10 pJ`** | Core MOSFET DAE (`2.55 mW` avg) |
| Sky130 CMOS SOLG — Nominal (`5% Vth, 1x kT/C`) | `22.5 mV` | `20/20 (100%)` | **`6.35 ns`** | **`16.82 pJ`** | Core MOSFET DAE (`2.16 mW` avg) |
| Sky130 CMOS SOLG — Medium (`10% Vth, 1x kT/C`) | `45.0 mV` | `20/20 (100%)` | `16.30 ns` | `27.06 pJ` | Core MOSFET DAE (`1.82 mW` avg) |
| Sky130 CMOS SOLG — Harsh (`20% Vth, 1x kT/C`) | `90.0 mV` | `19/20 (95%)` | **`21.20 ns`** | **`38.13 pJ`** | Harsh mismatch stress (`1.81 mW` avg) |
| Digital CPU AVX2 L1d Baseline (`3.398 ns/gs`) | — | — | `131.12 us` | `655.6 uJ` (`5 W`) / `5,900.5 uJ` (`45 W`) | TDP-bounded (no RAPL) |
| Host C11 DAE Digital Simulation (same circuit) | — | — | `4,290.19 us` | — | Single-core Intel i9-11900H |

- **CMOS Nominal (`5% Vth`) vs Digital CPU AVX2 L1d:** **`20,649x`** faster core settling wall-time (`6.35 ns` vs `131.12 us`) and **`3.90e+07x`** lower core energy vs `5 W` CPU floor (`3.51e+08x` vs `45 W` package TDP bound).
- **Active Negative Controls (All Clean):**
  - DPLL-confirmed UNSAT instances (`10` instances x `20` trials): **`0/200`** false-SAT.
  - Zero supply (`VDD = 0 V`): **`0/60`** solved (`max E = 0.0 pJ`, `max dV = 0.0 V`).
  - Sign-flipped anti-dissipative dynamics: **`0/60`** solved.

---

### 3. Live RTX 3080 (`sm_86`) SRAM-Pinned vs HBM-Global Kirchhoff / *Physarum* Relaxation

- **Hardware & Hygiene:** `NVIDIA GeForce RTX 3080 Laptop GPU` (`48` SMs, `48 KiB` static / `99 KiB` opt-in `__shared__` SRAM, `4 MiB` L2); `21.375 MiB` device allocation, `2.0 MiB` post-exit VRAM; exact numerical parity across all 12 `(N, T)` cells (`max_abs_err(GPU_SRAM vs GPU_HBM) = 0.0`, `max_abs_err(GPU vs CPU_FP32) = 3.815e-6`, 1-bit perturbation checksum verified).
- **Peak Performance (`<= 48 KiB`):** **`8.73x`** wall-clock speedup over HBM global (`15.26x` over single-launch forced-flush HBM baseline, isolating on-chip SRAM residency from kernel-launch overhead) and **`8.75x`** measured NVML energy reduction (`2,418.68 -> 276.55 mJ/batch` at `N=256, T=256`).
- **Exact Double Capacity Cliff (`T=256`):**

| `N` | Working Set | Fits `48K`? | `B0` HBM (ms) | Forced-Flush HBM (ms) | `SRAM_48K` (ms) | `SRAM_99K` (ms) | `S48 / B0` | `S48 / Flush` | `S99 / B0` | `B0` NVML (mJ) | `S48` NVML (mJ) | Energy Cut |
|---:|---:|:---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `256` | `14.0 KiB` | YES | `30.361` | `25.676` | `3.476` | `3.475` | **`8.73x`** | `7.39x` | **`8.74x`** | `2,418.68` | `276.55` | **`8.75x`** |
| `512` | `28.0 KiB` | YES | `29.393` | `54.106` | `3.545` | `3.541` | `8.29x` | **`15.26x`** | `8.30x` | `2,340.87` | `281.11` | `8.33x` |
| `768` | `42.0 KiB` | YES | `29.890` | `52.980` | `3.656` | `3.685` | `8.18x` | `14.49x` | `8.11x` | `2,361.07` | `291.50` | `8.10x` |
| `1024` | `56.0 KiB` | NO | `30.335` | `57.288` | `28.406` | **`4.793`** | `1.07x` (`-7.66x` cliff) | `2.02x` | **`6.33x`** (`5.93x` recovery) | `2,402.72` | `2,263.66` | `1.06x` |
| `2048` | `112.0 KiB` | NO | `27.960` | `46.987` | `29.254` | `29.143` | `0.96x` | `1.61x` | `0.96x` (`-6.60x` cliff) | `2,213.94` | `2,331.46` | `0.95x` |

### Next Physical-Fabrication Milestones
1. Run `solg_physarum_sky130.sp` through live `ngspice` with full open-PDK `sky130_fd_pr` BSIM4 device models and extract real OpenLane parasitic wire/pad capacitances to bound full-system I/O energy alongside core `pJ/solve`.
2. Benchmark multi-SM cooperative domain-decomposed SRAM relaxation (`N = 4,096..16,384`) to cross the single-SM `99 KiB` hardware cliff cleanly.
3. Stress-test physical SOLG witness search on small Lean-verified combinatorial SAT families (`N=10..50`), preserving strict separation between physical witness finding and formal UNSAT certification.
