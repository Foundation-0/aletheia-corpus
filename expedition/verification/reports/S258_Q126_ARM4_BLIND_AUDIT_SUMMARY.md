# BLIND_AUDIT_Q126_ARM4_VIBE

- Source log: `$HOME/Projects/expedition/scratch/BLIND_AUDIT_Q126_ARM4_VIBE.json` (`sha256:0c1393ecd8ed545e`)

All files and key sections of `ARM4_RESULTS.json` (2524 lines: oracle, 4A grid/R5/P5, 4B sweep/cliff/parity/telemetry) have been read. Numerical spot-checks of every report table cell against the results JSON match.

## Audit Checklist

**1. Exact-Q Circuit & Traffic Oracle — PASS**
`exact_q_circuit_oracle.py` uses only `fractions.Fraction`/`int` (self-policed by `_contains_float`, line ~430), zero bare `assert`s (uses `raise TypeError/ValueError/SystemExit`), and non-vacuous proofs: KCL==0 + source/sink balance + Tellegen==0 + Thomson strict increase + R5 perturbed-KCL≠0 (lines 100–140); RC dE/dt=−ΣG·ΔV² identity, exact Backward-Euler Lyapunov residual, CFL Forward-Euler, sign-flip control (lines 155–260); Shichman-Hodges regimes + mid-rail inverter KCL + VDD=0 shutoff + Pelgrom sensitivity (lines 280–330); SRAM/HBM traffic with exact T and (31/18)·T ratios and cliff-crossing checks (lines 335–420). Results JSON confirms all residuals `0/1`, cliffs N=877/N=1810.

**2. Part 4A CMOS Physics & Netlist Integrity — PASS**
Honest tagging: `SPICE_BINARY_UNAVAILABLE_PHYSICAL_MOSFET_DAE_SIMULATED` in `run_arm4_spice_sram.py:60-63`, verdict, and report. `cmos_solg_physics.c` implements smooth EKV/S-H MOSFET nodal KCL (C·dV/dt = I_up − I_dn), RK4-Simpson pJ energy integration, Pelgrom σ_Vth grid (0–20%), kT/C noise (kT/C 55 fF = 0.2745 mV matches `.sp`). R5 controls (DPLL-confirmed UNSAT 10/10, VDD=0 → 0 pJ/0 dV, sign-flip 0/60) all pass in `ARM4_RESULTS.json`.

**3. Part 4B CUDA Kernel & NVML Integrity — PASS**
Fair equivalence across `B0_hbm_global`/`R5_hbm_forced_flush`/`M_sram_pinned_48k`/`M_sram_optin_99k`; parity honestly reported: GPU-vs-HBM `0.0`, GPU-vs-CPU `3.815e-06` (<1e-5), 1-bit checksum changed. NVML sampler: atomic stop flag + mutex + `join()` before collect (`sram_kirchhoff_bench.cu:530-560`), `nvmlShutdown()` after `cudaDeviceReset()`. 48 KiB (N=877) and 99 KiB (N=1810) cliffs honestly disclosed in oracle docstring, `.cu` header, results, verdict, and report.

**4. Programmatic Verdict & Report Fidelity — PASS**
All 11 gates in `ARM4_VERDICT.json` are `bool(...)` expressions over results in `build_verdict` (`run_arm4_spice_sram.py`) — zero hardcoded booleans; `test_06` recomputes verdict+report and asserts byte-equality with stored files. Spot-checked every `ARM4_REPORT.md` number (grid table, CPU baseline 131.12 µs / 655.6 / 5900.5 µJ / NULL_RAPL, 20649x, 3.90e+07x, speedups 8.73x/15.26x/8.75x, cliff drops 7.66x/5.93x/6.60x, 12-row sweep table, SHA manifest) against `ARM4_RESULTS.json` — all consistent.

**5. Epistemic Honesty — PASS**
`novelty_tag=N0` disclosed; `NULL_RAPL` TDP-bounded CPU baseline caveat in report and `scope_caveat`; DAE-vs-ngspice distinction (`SPICE_BINARY_UNAVAILABLE...`) in verdict, report Law-4 line, and law5_obstruction.

## DEFECTS
- [P2] `sram_kirchhoff_bench.cu:742` — comment claims "total ~24.8 MiB" device buffers; actual `total_alloc_bytes` = 22,413,312 B = **21.375 MiB** (correctly reported in `gpu_telemetry.device_alloc_mib` and the report). Comment-only inaccuracy.
- [P2] `cmos_solg_physics.c:559` — `kcl_check = |C·dV/dt − (I_up−I_dn)|` is tautological since `dv_dt` is defined as `(I_up−I_dn)/C` on line 558; the reported `max_kcl_residual_a = 5.421e-20 A` is roundoff self-consistency, not an independent conservation law. Real correctness evidence rests on the solve-rate gates and R5 controls, which do pass.

## OVERALL VERDICT: PASS
