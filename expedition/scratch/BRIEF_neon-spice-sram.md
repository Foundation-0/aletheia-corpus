# Pioneer Brief: EXP-Q126 Arm 4 — Physical Silicon Beyond Von Neumann (SkyWater-130 CMOS SOLG Circuit Physics + RTX 3080 SRAM-Pinned Kirchhoff/Physarum Kernel)

## Mission & Scientific Frontier
Simulating Kirchhoff / Physarum / SOLG dynamics as standard Von Neumann loops pays DRAM/HBM round-trip impedance on every single timestep. Your pioneer mission pushes BOTH physical frontiers where silicon *physically computes* along paths of least resistance:

1. **Part 4A — Transistor-Level CMOS `SOLG` + *Physarum* Circuit Physics (`OptiFab` / SkyWater-130):**
   - Check what circuit simulators exist on this machine (`which ngspice xyce gnucap iverilog verilator`).
   - Emit a clean, valid, standalone **SkyWater-130-calibrated SPICE netlist (`solg_physarum_sky130.sp`)** modeling a bidirectional CMOS Self-Organizing Logic Gate (`SOLG` 3-SAT clause + resistive/*Physarum* adaptive conductance feedback loop) with realistic 130nm MOSFET parameters (`Vth = 0.45 V`, `VDD = 1.8 V`, `R_on`, parasitic `C_gs/C_gd`, Pelgrom `Vth` mismatch `sigma_Vth`, and `kT/C` thermal noise).
   - **If `ngspice` is installed:** run real `.tran` SPICE transient simulations across matched SAT/UNSAT & mismatch/noise sweeps, measuring real **`ns` settling time** and real **integrated `pJ/solve` ($\int V_{DD} I_{DD}(t)\,dt$)** vs digital CPU `µJ/solve`!
   - **If `ngspice` is NOT installed:** honestly disclose `SPICE_BINARY_UNAVAILABLE` (Law 4!), keep the generated `solg_physarum_sky130.sp` syntax-verified & ready for external `ngspice`, AND build a high-fidelity **physical MOSFET nodal-KCL + parasitic-capacitance DAE circuit simulator (`cmos_solg_physics.c` + Python)** implementing Shichman–Hodges/EKV MOSFET `I_ds(V_gs, V_ds)` currents, finite `C_node` RC charging, Pelgrom `Vth` mismatch (`0%..20%`), `kT/C` thermal noise, and real **`pJ/solve` energy integration** (`E = int V_DD * I_DD dt`), comparing against digital CPU `µJ/solve` from EXP-Q124 P5!

2. **Part 4B — RTX 3080 CUDA SRAM (`__shared__`, ~10 TB/s)-Pinned Kirchhoff / *Physarum* Kernel (SOLE GPU USER!):**
   - Check `which nvcc` and `nvidia-smi` first!
   - Compile a tiny raw CUDA C++ benchmark binary under `$HOME/hf-releases/s258-silicon-conductive-medium/arm4/sram_kirchhoff_bench` (ZERO PyTorch multi-GB loads! Pure lightweight `nvcc -O3 -arch=sm_86` raw CUDA `<50 MiB` VRAM!).
   - Wrap EVERY GPU execution strictly with `host_resource_guard.py`:
     `python3 -I -B "$HOME/.gemini/config/plugins/aletheia-research/scripts/host_resource_guard.py" --exec --min-mem-gib 6 --require-gpu-idle --timeout-seconds 60 -- <binary>`
     (Confirm `nvidia-smi < 50 MiB` after exit and zero residual GPU processes!).
   - Benchmark **Multi-Step Iterative Kirchhoff / *Physarum* Graph Relaxation (`T = 64, 256` relaxation steps per launch)** across graph sizes crossing the RTX 3080 **`48 KiB` Shared-Memory (`__shared__`) cliff**:
     * `B0_hbm_global`: Standard kernel launching 1 step per HBM/global-memory round-trip (classic Von Neumann bottleneck!)
     * `M_sram_pinned`: **SRAM-Pinned Kirchhoff / *Physarum* Kernel** keeping node potentials `V`, conductances `D`, and sparse adjacency 100% resident inside on-chip `__shared__` SRAM for all `T` steps with `__syncthreads()`, writing back to VRAM ONLY on convergence!
   - Measure: real **CUDA Event wall-clock time (`µs` / `ms`)**, real **NVML average power & `mJ/solve`** (sampled cleanly with lock + thread join before `nvmlShutdown()`!), exact numerical parity (`max_abs_err < 1e-5` between `M_sram_pinned` and `B0_hbm_global` AND CPU reference!), and the **exact physical SRAM-cliff crossover** where graph working set exceeds `48 KiB`!

## Workspace & Strict Hygiene Rules
- Code & reports directory: `$HOME/Projects/expedition/track-s258-silicon-conductive-medium/arm4_spice_sram/`
- Compiled binaries ONLY under: `$HOME/hf-releases/s258-silicon-conductive-medium/arm4/` (**ZERO `.so`/ELF/binaries/`.pyc`/`.npy` inside `$HOME/Projects/expedition/`!**)
- Inspect `$HOME/Projects/expedition/track-s256-resistance-solg-lean/arm_bd_solg_physarum/solg_sim.py` & `track-s255-silicon-impedance/STAGE1_VERDICT.json` (P5 digital baseline!).

## Required Deliverables
1. **`solg_physarum_sky130.sp`** (clean standalone SPICE netlist) + **`cmos_solg_physics.c`** (compiled + ASan+UBSan `rc=0 stderr=""` under `$HOME/hf-releases/s258-silicon-conductive-medium/arm4/`) + real `ngspice` run if available (honest mode tagging!).
2. **`sram_kirchhoff_bench.cu`** (compiled via `nvcc -O3 -arch=sm_86` under `$HOME/hf-releases/s258-silicon-conductive-medium/arm4/` — or honest `NVCC_UNAVAILABLE` fallback to C11 AVX2 L1d-pinned vs DRAM-flushed Kirchhoff if `nvcc` is absent!).
3. **`exact_q_circuit_oracle.py`** (pure `fractions.Fraction`/`int`, zero floats, zero bare `assert`s):
   - Exact rational KCL current conservation (`sum I_node == 0`), Tellegen power balance (`sum V_e I_e == V_s I_s`), RC energy dissipation monotonicity (`dE/dt <= 0`), and SRAM-vs-HBM arithmetic-intensity traffic ratio (`T`-fold HBM byte reduction!).
4. **`run_arm4_spice_sram.py`**:
   - Runs Part 4A (CMOS `SOLG` mismatch/noise sweep + `ns` settling + `pJ/solve` energy + `R5_unsat_zero_false_sat` + `R5_vdd_zero_no_solve`), Part 4B (RTX 3080 SRAM-pinned vs HBM-global Kirchhoff/*Physarum* + NVML energy + `R5_hbm_forced_flush` proving SRAM residency causes the speedup!), and exact-$\mathbb{Q}$ oracle!
   - Emits `ARM4_RESULTS.json`, `ARM4_VERDICT.json` (100% programmatically derived, ZERO hardcoded booleans!), and `ARM4_REPORT.md` (100% programmatically derived from JSON!).
5. **`test_arm4_spice_sram.py`**:
   - Tests exact-$\mathbb{Q}$ oracle, C11 ASan+UBSan `rc=0 stderr=""`, GPU/CPU numerical parity, all R5 controls, and report↔JSON parity (`0` bare `assert`s!).

## Verification & Mandatory Worker Handoff (SOP-17)
- Run `3x -I` (`-I -B`, `-I -O -B`, `-I -B -W error`) on `test_arm4_spice_sram.py`.
- Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check $HOME/Projects/expedition/track-s258-silicon-conductive-medium/arm4_spice_sram --safety-scan --include-host-hygiene` (PASS, 0 leaks, 0 `.pyc`/ELF).
- Write `SHA256SUMS` under `$HOME/hf-releases/s258-silicon-conductive-medium/arm4/`.
- **FINAL TURN MANDATORY:** Call `post_message` (`<=8` lines / `<=1,500 B`, starting with `[done] neon-spice-sram`, reporting CMOS settling `ns` & `pJ/solve`, RTX 3080 SRAM-vs-HBM speedup & NVML `mJ`, R5 margins, verdict, SHA-256s) AND `swarm_wait` in the **SAME** final turn! Never end with `tool_calls=[]`.
