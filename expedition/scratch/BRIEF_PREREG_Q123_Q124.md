# Task: SOP-12 & SOP-19 Preregistration for Track S255 (EXP-Q124) & Track S256 (EXP-Q123)

Work strictly as ONE agent. Use `PYTHONDONTWRITEBYTECODE=1`. Never write raw user home paths (use `$HOME/...` or relative paths) and never include secrets in any output. Do NOT touch `$HOME/Projects/expedition/track-s254-aletheia-micromodels/`.

## Objectives
1. Inspect the relevant sections of `$HOME/Projects/expedition/cartography/SESSION_CHECKPOINT_2026-12-01_1547CST.md` (especially `EXP-Q123`, `EXP-Q124`, Lean walls, Series-Parallel Effective Resistance, Silicon Roofline & Impedance) so every concept and design constraint is faithfully captured.
2. Run `SOP-19` Turn-0 Domain-Stripped Interposition for BOTH tracks using:
   `python3 -I -B "$HOME/Projects/expedition/tools/portal_ingest_interpose.py" --title ... --text ... --json`
   Strip domain nouns to raw mathematical/systems primitives (roofline bandwidth/compute ratio, cache hierarchy impedance, energy-delay product, SIMD bit-parallel boolean evaluation, exact integer rational arithmetic, sparse top-k dispatch crossover, AND-OR hypergraph harmonic/series resistance, Thomson-Rayleigh monotonicity, Lyapunov ODE relaxation under multiplicative disorder/noise, neural heuristic + formal kernel split).
   Save full JSON outputs to:
   - `$HOME/Projects/expedition/track-s255-silicon-impedance/INTERPOSE_Q124.json`
   - `$HOME/Projects/expedition/track-s256-resistance-solg-lean/INTERPOSE_Q123.json`
3. Write rigorous, publication-grade falsifiable preregistration `$HOME/Projects/expedition/track-s255-silicon-impedance/PREREG_Q124.md`:
   - **Title:** Track S255 / EXP-Q124 — Innate Silicon Roofline & Computational Impedance Metrology (`eta_hw` and `J/op`)
   - **Exact Operator Definitions:** Silicon Roofline ceiling `T_roof(N_ops, N_bytes, level) = max(N_ops / P_peak, N_bytes / B_level)`, Hardware Impedance `eta_hw = T_meas / T_roof >= 1` (dimensionless), Energy Impedance & `J/op` (RAPL `/sys/class/powercap/intel-rapl*` if accessible with honest fallback disclosure + NVML for RTX 3080).
   - **Stage-1 Hardware Calibration & 5 Primitives:**
     - Calibrate exact local CPU (`L1d`, `L2`, `L3`, `DRAM` bandwidth, latency, `AVX2/FMA` peak) & GPU idle/compute ceiling.
     - `P1`: L2/L3-resident INT8 matvec at exact `M1..M6` fleet shapes (`86 KiB`..`660 KiB`: Python stdlib vs scalar C11 vs AVX2/SIMD C11, tracking exact impedance collapse).
     - `P2`: Bit-packed SIMD formal logic (`uint64_t` / `AVX2` 256-bit parallel truth-table & CNF clause evaluation vs scalar Python evaluator).
     - `P3`: Exact-Q rational arithmetic (`__int128` dot-product/canonicalization vs Python `fractions.Fraction`).
     - `P4`: Sparse `ReLU^2` micro-MoE dispatch (top-2/8 sparse vs dense matvec crossover `N*` inside L2/L3).
     - `P5`: Continuous-time `SOLG` / Series-Parallel Resistance ODE step (gate-steps/s & energy/step feeding `EXP-Q123`).
   - **Falsifiable Hypotheses, Matched Controls, R5 Negative Controls** (cold-cache flush control, volatile checksum sink proving zero dead-code elimination, memory-bound vs compute-bound regime switch), **Kill-Gates `KG-0..KG-4`** (C11 ASan+UBSan `stderr==""`, `3x -I` bit-exact/tolerance parity, `WEIGHTS=0 / ELF=0` inside `expedition/` — compiled binaries staged under `$HOME/hf-releases/s255-silicon-impedance/`), **Law-4 `N0` baseline** (crediting Williams-Waterman-Patterson Roofline 2009, Horowitz 2014 energy metrology) & **SOP-19 Interpose Transfer/Obstruction Table**.
4. Write rigorous, publication-grade falsifiable preregistration `$HOME/Projects/expedition/track-s256-resistance-solg-lean/PREREG_Q123.md`:
   - **Title:** Track S256 / EXP-Q123 — Physical Path of Least Resistance: Silicon Bidirectional `SOLG` Logic & Series-Parallel Effective-Resistance Proving
   - **Exact 3-Arm Architecture:**
     - **Arm A (Pure-`Init` Lean 4 Theory — `S256_Resistance.lean`):** Formalize Series-Parallel Effective Resistance on finite AND-OR proof trees/DAGs in exact positive rational/scaled-`Nat` arithmetic (ZERO `Float`, ZERO `Mathlib`, ZERO `sorry`, live `#print axioms` strictly `Init`-only): prove (i) Thomson-Rayleigh monotonicity, (ii) parallel dominance (`R_or <= min R_i`), (iii) series additivity & bounds, (iv) strict discrete Lyapunov energy descent for least-resistance routing.
     - **Arm B (`OptiFab` Silicon `SOLG` ODE & Mismatch Stress Test):** Clean-room simulator of bidirectional Self-Organizing Logic Gates (`AND`/`OR`/`XOR`/3-SAT clauses) with realistic CMOS conductance mismatch (`0%`, `5%`, `10%`, `20%`) + thermal noise `sigma_th`. Matched head-to-head vs `B0` (random walk), `B1` (WalkSAT), `B2` (DPLL unit-prop) on planted & random 3-SAT instances (`N=10..50`, `alpha=4.26`), logging solve rate, wall-time, chaos/mismatch breakdown cliff, and silicon energy-delay product (calibrated by `EXP-Q124` P5).
     - **Arm C (Series-Parallel Resistance Prover on Real Lean 4 Theorems):** Combine `M5` (`aletheia-lean-triage` `0.39 ms` cost predictor `Phi_hat`) with AND-OR Series-Parallel effective-resistance branch ranking + real `lake env lean` kernel oracle (`KG-0`: neural scores NEVER bypass kernel) on held-out pure-`Init` theorems from `M5` test split (zero train overlap), vs `B0` (BFS), `B1` (syntax-length), `B2` (greedy `M5` without parallel aggregation).
   - **Falsifiable Hypotheses, R5 Negative Controls** (scrambled resistance weights, sign-flipped conductance, unsatisfiable planted-contradiction 3-SAT must yield `0%` false-SAT), **Kill-Gates `KG-0..KG-4`**, **Law-4 `N0` baseline** (crediting Doyle & Snell 1984, Traversa & Di Ventra 2015/2017 MemComputing/SOLG, Bellman soft-min/Thomson's Principle), and **SOP-19 Interpose Transfer/Obstruction Table**.
5. Append `EXP-Q123` and `EXP-Q124` cleanly to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` (do NOT alter existing rows!) and append a single timestamped Preregistration Amendment entry with full SHA-256 hashes of all 4 files to `$HOME/Projects/expedition/verification/AUDIT_LOG.md`.
6. Run safety scan on both preregistrations:
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s255-silicon-impedance/PREREG_Q124.md" --safety-scan`
   - `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s256-resistance-solg-lean/PREREG_Q123.md" --safety-scan`
   Fix any safety-scan finding until BOTH return PASS (`0` leaks).
7. Write concise `<=18` line receipt `$HOME/Projects/expedition/scratch/PREREG_Q123_Q124_RECEIPT.md` with exact SHA-256s of `PREREG_Q124.md`, `PREREG_Q123.md`, `INTERPOSE_Q124.json`, `INTERPOSE_Q123.json`, `EXPERIMENTATION_QUEUE.md`, `AUDIT_LOG.md`, top `SOP-19` hits/obstructions, and `audit-check` statuses.
