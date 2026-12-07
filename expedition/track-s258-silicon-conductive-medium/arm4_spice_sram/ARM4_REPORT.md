# EXP-Q126 Arm 4 Report — Physical Silicon Beyond Von Neumann

- **Track / Scope:** `Track S258 / EXP-Q126 Arm 4` (`novelty_tag=N0`)
- **Overall Verdict:** **`ARM4_PASS`** (`all_gates_pass=True`)
- **Part 4A Mode (Law 4 Disclosure):** `SPICE_BINARY_UNAVAILABLE_PHYSICAL_MOSFET_DAE_SIMULATED` (host check: `ngspice=None`, `xyce=None`, `gnucap=None`)
- **Part 4B Hardware:** `NVIDIA GeForce RTX 3080 Laptop GPU` (`cc 8.6`, `48` SMs, `49152` B static / `101376` B opt-in SRAM, `4` MiB L2)

## 1. Exact-$\mathbb{Q}$ Circuit Physics & Memory-Traffic Oracle

- Zero-float arithmetic verified: `True` | All proofs passed: `True`
- Resistor networks certified (`KCL == 0`, `I_src + I_snk == 0`, `Tellegen == 0`, Thomson strict increase): `4/4`
- RC energy dissipation monotonicity (`dE/dt = -63/40`, continuous residual `0/1`, Backward-Euler Lyapunov residual exact zero: `True`, R5 sign-flip `dE/dt = 63/40`): `True`
- Shichman–Hodges MOSFET exact-$\mathbb{Q}$ KCL (`V_DD=9/5 V`, `V_th=9/20 V`, mid-rail KCL residual `0/1`, R5 `VDD=0` power `0/1`): `True`
- SRAM-vs-HBM exact traffic theorem (`56 B/node`, `48 KiB` static cliff `N=877`, `99 KiB` opt-in cliff `N=1810`, exact `T`-fold vs fused global and `(31/18)*T` vs 2-phase HBM): `True`

## 2. Part 4A — SkyWater-130 CMOS SOLG + *Physarum* Circuit Physics

- Standalone SPICE netlist `$HOME/Projects/expedition/track-s258-silicon-conductive-medium/arm4_spice_sram/solg_physarum_sky130.sp`: `syntax_valid=True` (`97` cards, `3` balanced subcircuits, models `sky130_nfet_01v8, sky130_pfet_01v8`).
- ASan + UBSan C11 verification (`$HOME/hf-releases/s258-silicon-conductive-medium/arm4/cmos_solg_physics_san`): `rc=0`, `stderr_empty=True`, `stdout="CMOS_SOLG_SAN_PASS spice3_ns=2.50 spice3_pJ=0.869 n20_ns=15.70 n20_pJ=16.20 vdd0_pJ=0.0 unsat_false_sat=0"`.
- 3-var / 7-clause SPICE reference circuit: ideal `t=1.70 ns`, `E=0.766 pJ`; Sky130 Pelgrom 4.4% + 1x kT/C `t=2.40 ns`, `E=0.862 pJ`.
- Global max KCL residual across `1200` MOSFET DAE runs: `5.421e-20 A`.

### Pelgrom $V_{th}$ Mismatch $\times$ $kT/C$ Thermal Noise Sweep (`N in {10, 20, 30}`, `alpha=4.26`)

| Cell (`dVth`, `kT/C`) | `sigma_Vth` (mV) | All-N Solve | All-N Med `ns` | All-N Med `pJ` | `N=30` Solve | `N=30` Med `ns` | `N=30` Med `pJ` | `N=30` Avg `mW` |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `dvth_0.00_ktc_0.0` | 0.0 | 60/60 (100.0%) | 3.60 | 6.84 | 20/20 (100.0%) | 4.45 | 12.10 | 2.55 |
| `dvth_0.00_ktc_1.0` | 0.0 | 60/60 (100.0%) | 3.60 | 6.84 | 20/20 (100.0%) | 4.40 | 12.03 | 2.55 |
| `dvth_0.00_ktc_10.0` | 0.0 | 60/60 (100.0%) | 3.60 | 6.82 | 20/20 (100.0%) | 4.45 | 12.10 | 2.53 |
| `dvth_0.00_ktc_50.0` | 0.0 | 60/60 (100.0%) | 3.60 | 6.97 | 20/20 (100.0%) | 4.40 | 12.44 | 2.53 |
| `dvth_0.05_ktc_0.0` | 22.5 | 60/60 (100.0%) | 4.00 | 8.29 | 20/20 (100.0%) | 6.35 | 16.82 | 2.16 |
| `dvth_0.05_ktc_1.0` | 22.5 | 60/60 (100.0%) | 4.00 | 8.29 | 20/20 (100.0%) | 6.35 | 16.82 | 2.16 |
| `dvth_0.05_ktc_10.0` | 22.5 | 60/60 (100.0%) | 4.00 | 8.28 | 20/20 (100.0%) | 6.20 | 16.48 | 2.16 |
| `dvth_0.05_ktc_50.0` | 22.5 | 60/60 (100.0%) | 4.10 | 7.98 | 20/20 (100.0%) | 6.40 | 16.91 | 2.23 |
| `dvth_0.10_ktc_0.0` | 45.0 | 59/60 (98.3%) | 4.50 | 9.56 | 20/20 (100.0%) | 16.30 | 27.08 | 1.88 |
| `dvth_0.10_ktc_1.0` | 45.0 | 60/60 (100.0%) | 4.65 | 9.91 | 20/20 (100.0%) | 16.30 | 27.06 | 1.82 |
| `dvth_0.10_ktc_10.0` | 45.0 | 60/60 (100.0%) | 4.65 | 9.95 | 20/20 (100.0%) | 16.30 | 27.07 | 1.87 |
| `dvth_0.10_ktc_50.0` | 45.0 | 60/60 (100.0%) | 4.50 | 9.77 | 20/20 (100.0%) | 16.90 | 27.46 | 1.79 |
| `dvth_0.15_ktc_0.0` | 67.5 | 59/60 (98.3%) | 9.40 | 13.50 | 20/20 (100.0%) | 26.85 | 50.62 | 1.72 |
| `dvth_0.15_ktc_1.0` | 67.5 | 59/60 (98.3%) | 9.60 | 14.41 | 20/20 (100.0%) | 24.15 | 41.32 | 1.75 |
| `dvth_0.15_ktc_10.0` | 67.5 | 59/60 (98.3%) | 9.60 | 14.44 | 20/20 (100.0%) | 24.45 | 41.14 | 1.64 |
| `dvth_0.15_ktc_50.0` | 67.5 | 59/60 (98.3%) | 9.80 | 14.64 | 20/20 (100.0%) | 23.00 | 36.77 | 1.66 |
| `dvth_0.20_ktc_0.0` | 90.0 | 57/60 (95.0%) | 14.20 | 22.09 | 19/20 (95.0%) | 21.10 | 39.50 | 1.95 |
| `dvth_0.20_ktc_1.0` | 90.0 | 59/60 (98.3%) | 14.50 | 25.34 | 19/20 (95.0%) | 21.20 | 38.13 | 1.81 |
| `dvth_0.20_ktc_10.0` | 90.0 | 58/60 (96.7%) | 13.55 | 20.00 | 19/20 (95.0%) | 20.80 | 35.91 | 1.95 |
| `dvth_0.20_ktc_50.0` | 90.0 | 59/60 (98.3%) | 13.40 | 25.41 | 19/20 (95.0%) | 19.80 | 39.76 | 1.96 |

### Physical CMOS vs EXP-Q124 P5 Digital CPU Baseline (`N=30`, `M=128`, `384` literal gates)

| Platform / Regime | Settling / Solve Wall Time | Energy / Solve | Energy Policy / Note |
|---|---:|---:|---|
| SkyWater-130 CMOS SOLG (Ideal 0% Vth) | `4.45 ns` | `12.10 pJ` | Physical MOSFET DAE core integration |
| SkyWater-130 CMOS SOLG (5% Vth, 1x kT/C) | `6.35 ns` | `16.82 pJ` | Physical MOSFET DAE core integration |
| SkyWater-130 CMOS SOLG (20% Vth, 1x kT/C) | `21.20 ns` | `38.13 pJ` | Harsh mismatch stress (`90 mV` sigma) |
| Digital CPU EXP-Q124 P5 AVX2 (L1d `3.398 ns/gs`) | `131.12 us` | `655.6 uJ` (5W floor) / `5900.5 uJ` (45W TDP) | `NULL_RAPL` (TDP-bounded) |
| Host C11 DAE Digital Simulation (same circuit) | `4290.19 us` | — | Direct single-core wall-clock on i9-11900H |

- **CMOS (5% Vth) vs EXP-Q124 P5 AVX2:** `20649x` faster wall-time; `3.90e+07x` lower core energy vs 5W CPU floor (`3.51e+08x` vs 45W package TDP bound).
- **Part 4A R5 Negative Controls:** `R5_unsat_zero_false_sat` = `0/200` (`10/10` DPLL-confirmed UNSAT); `R5_vdd_zero_no_solve` = `0/60` (`max_E=0.0 pJ`, `max_dV=0.0 V`); `R5_sign_flipped_anti_dissipative` = `0/60`.

## 3. Part 4B — RTX 3080 (`sm_86`) SRAM-Pinned vs HBM-Global Kirchhoff / *Physarum* Kernel

- Guard & VRAM hygiene: `host_resource_guard.py rc=0`, device allocations `21.38 MiB` (`<50 MiB`), post-exit VRAM `2.0 MiB`, residual GPU apps `0`.
- Exact numerical parity across all 12 `(N, T)` cells: `max_abs_err(GPU_SRAM vs GPU_HBM) = 0.000e+00`, `max_abs_err(GPU vs CPU_FP32) = 3.815e-06` (`<1e-5` PASS), 1-bit perturbation checksum changed: `True`.
- **Peak SRAM-Pinned Speedup (`<=48 KiB`):** **`8.73x`** over `B0_hbm_global` and **`15.26x`** over single-launch `R5_hbm_forced_flush` (isolating SRAM residency from kernel-launch overhead!); peak NVML energy reduction **`8.75x`**.
- **Exact Physical `48 KiB` Static SRAM Cliff (`T=256`, `N=768 [42 KiB] -> N=1024 [56 KiB]`):** `M_sram_pinned_48k` speedup over `B0_hbm_global` drops **`7.66x`** (`8.18x -> 1.07x`).
- **Ampere `99 KiB` Opt-In Recovery & Hard Hardware Ceiling (`N=1024 -> N=2048 [112 KiB]`):** At `N=1024` (`56 KiB`), `M_sram_optin_99k` recovers **`5.93x`** over spilled-48K (`6.33x` vs `B0`), then collapses **`6.60x`** at `N=2048` (`112 KiB > 99 KiB`, `0.96x` vs `B0`).

| `N` | `T` | `W` (KiB) | `<=48K` | `B0` (ms) | `R5_flush` (ms) | `SRAM_48K` (ms) | `SRAM_99K` (ms) | `S48/B0` | `S48/R5` | `S99/B0` | `B0` NVML (mJ) | `S48` NVML (mJ) | `E_ratio` |
|---:|---:|---:|:---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 128 | 64 | 7.0 | YES | 6.875 | 5.918 | 0.912 | 0.945 | 7.53x | 6.49x | 7.28x | 150.21 | 31.98 | 4.70x |
| 128 | 256 | 7.0 | YES | 27.539 | 23.821 | 3.569 | 3.595 | 7.72x | 6.67x | 7.66x | 2016.41 | 283.61 | 7.11x |
| 256 | 64 | 14.0 | YES | 7.557 | 6.367 | 0.914 | 0.913 | 8.27x | 6.97x | 8.28x | 599.27 | 72.90 | 8.22x |
| 256 | 256 | 14.0 | YES | 30.361 | 25.676 | 3.476 | 3.475 | 8.73x | 7.39x | 8.74x | 2418.68 | 276.55 | 8.75x |
| 512 | 64 | 28.0 | YES | 7.344 | 13.563 | 0.915 | 0.910 | 8.02x | 14.82x | 8.07x | 584.01 | 72.49 | 8.06x |
| 512 | 256 | 28.0 | YES | 29.393 | 54.106 | 3.545 | 3.541 | 8.29x | 15.26x | 8.30x | 2340.87 | 281.11 | 8.33x |
| 768 | 64 | 42.0 | YES | 7.458 | 13.263 | 0.940 | 0.945 | 7.94x | 14.11x | 7.89x | 595.24 | 73.93 | 8.05x |
| 768 | 256 | 42.0 | YES | 29.890 | 52.980 | 3.656 | 3.685 | 8.18x | 14.49x | 8.11x | 2361.07 | 291.50 | 8.10x |
| 1024 | 64 | 56.0 | NO | 7.575 | 14.330 | 7.094 | 1.247 | 1.07x | 2.02x | 6.07x | 603.47 | 565.31 | 1.07x |
| 1024 | 256 | 56.0 | NO | 30.335 | 57.288 | 28.406 | 4.793 | 1.07x | 2.02x | 6.33x | 2402.72 | 2263.66 | 1.06x |
| 2048 | 64 | 112.0 | NO | 6.979 | 11.644 | 7.270 | 7.257 | 0.96x | 1.60x | 0.96x | 552.09 | 575.02 | 0.96x |
| 2048 | 256 | 112.0 | NO | 27.960 | 46.987 | 29.254 | 29.143 | 0.96x | 1.61x | 0.96x | 2213.94 | 2331.46 | 0.95x |

## 4. Programmatic Gate Verdict & Law-5 Obstruction

| Gate | Result |
|---|---|
| `G1_exact_q_oracle_zero_float_pass` | `PASS` |
| `G2_sky130_spice_netlist_syntax_valid` | `PASS` |
| `G3_cmos_c11_asan_ubsan_clean` | `PASS` |
| `G4_cmos_solg_high_solve_rate_and_kcl` | `PASS` |
| `G5_r5_unsat_zero_false_sat` | `PASS` |
| `G6_r5_vdd_zero_no_solve` | `PASS` |
| `G7_r5_sign_flipped_zero_solve` | `PASS` |
| `G8_rtx3080_sram_parity_lt_1e5` | `PASS` |
| `G9_rtx3080_sram_speedup_and_r5_flush_causality` | `PASS` |
| `G10_rtx3080_48k_and_99k_sram_cliff_verified` | `PASS` |
| `G11_rtx3080_guard_and_vram_hygiene` | `PASS` |

- **Law-5 Obstruction:** On-chip physical SRAM residency eliminates HBM round-trip impedance only while the graph working set fits inside per-SM shared memory (<=48 KiB static, <=99 KiB Ampere opt-in); beyond that physical capacity cliff (N>877 static, N>1810 opt-in at d=4), edge tables spill to L2/HBM and speedup collapses. Analog CMOS SOLG eliminates clock-step fetch overhead inside the core array, but physical ngspice execution is unavailable on this host (SPICE_BINARY_UNAVAILABLE -> DAE-simulated) and real tapeouts still pay off-chip CNF I/O and routing capacitance scaling at large N; zero P=NP claim.

## 5. Artifact SHA-256 Manifest

| Artifact | SHA-256 |
|---|---|
| `cmos_solg_physics.c` | `13f0a152da4cd7938848eaa345d371c3bd6d74ec04105f7ed5af00604ed93af1` |
| `exact_q_circuit_oracle.py` | `b139c27ea8d9517f660080b17b34d411247f54815ccd618878f913512e04b215` |
| `release/cmos_solg_physics` | `ecbb656274a4338f9c69b3c8c2c3d1f12594bc44c3aef619cf0ab41e6c464d31` |
| `release/cmos_solg_physics_san` | `c6ed09f260a4463311c0bf963b1b224b08e0a927f48503c3e239a782e6c6dc59` |
| `release/sram_kirchhoff_bench` | `776f14e3928d501c4b0ee3e5f5b8eef2b3edafb2df4256d90284847242fa9153` |
| `run_arm4_spice_sram.py` | `b1d49dd7fc2c4bb7e14056915540a7de147bcea32e16b8c038348177d39ce167` |
| `solg_physarum_sky130.sp` | `465d70abd4014e6f9bcaf883583d992e3653469b12fabeaf2a968cc60f857305` |
| `sram_kirchhoff_bench.cu` | `097291705c450942eeba12d3e343c97bbce32ca9a6563cd746ae5bd4d1be245a` |
