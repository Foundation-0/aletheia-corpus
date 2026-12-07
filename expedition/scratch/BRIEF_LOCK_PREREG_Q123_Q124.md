# Task: Fast 5-Call Lock of PREREG_Q124.md (S255) & PREREG_Q123.md (S256, incl. Arm D Fluid-Surge) + Ledger Appends

Work strictly as ONE agent. Complete in <= 6 tool calls (~60s).
- Do NOT read `SESSION_CHECKPOINT*` or full `AUDIT_LOG.md` or full `EXPERIMENTATION_QUEUE.md`!
- Use `PYTHONDONTWRITEBYTECODE=1`. Zero raw user home paths (`$HOME/...` or relative paths only).
- Do NOT touch `$HOME/Projects/expedition/track-s254-aletheia-micromodels/`.

## Already Completed on Disk
- `$HOME/Projects/expedition/track-s255-silicon-impedance/INTERPOSE_Q124.json` (`12,283 B`)
- `$HOME/Projects/expedition/track-s256-resistance-solg-lean/INTERPOSE_Q123.json` (`11,202 B`)
- `$HOME/Projects/expedition/scratch/PI_INSIGHT_FLUID_SURGE_OPT.md` (Arm D Fluid-Surge / Physarum spec)

## Exact 4-Step Execution Plan
1. **Single Python inspect call:** Print top 6 hits (pillar, title, score) from `INTERPOSE_Q124.json` and `INTERPOSE_Q123.json`, plus the last 8 lines of `cartography/EXPERIMENTATION_QUEUE.md` and `verification/AUDIT_LOG.md` (so your appended format matches existing rows exactly). Also read `scratch/PI_INSIGHT_FLUID_SURGE_OPT.md` (55 lines).
2. **Write `$HOME/Projects/expedition/track-s255-silicon-impedance/PREREG_Q124.md`:**
   - Track S255 / EXP-Q124: *Innate Silicon Roofline & Computational Impedance Metrology (`eta_hw` & `J/op`)*.
   - Include: exact Roofline & Impedance definitions (`T_roof = max(N_ops/P_peak, N_bytes/B_level)`, `eta_hw = T_meas / T_roof >= 1`, `J/op` via RAPL if readable w/ explicit fallback + NVML for RTX 3080); calibration of local Ryzen L1d/L2/L3/DRAM bandwidth & latency + AVX2/FMA peak; 5 exact primitives (`P1` L2/L3 INT8 matvec at `M1..M6` shapes `86..660 KiB` Python vs scalar C11 vs AVX2 C11, `P2` bit-packed `uint64`/`AVX2` SIMD formal logic vs Python, `P3` `__int128` exact-Q vs `fractions.Fraction`, `P4` sparse `ReLU^2` top-2/8 micro-MoE vs dense crossover `N*`, `P5` continuous `SOLG`/Physarum ODE step feeding Q123); falsifiable hypotheses `H1..H4`; R5 controls (cold-cache flush, volatile checksum sink proving 0 dead-code elimination, memory-vs-compute switch); Kill-Gates `KG-0..KG-4` (C11 ASan+UBSan `stderr==""`, `3x -I` parity, `WEIGHTS=0/ELF=0` inside `expedition/` — compiled binaries staged under `$HOME/hf-releases/s255-silicon-impedance/`); Law-4 `N0` baseline (Williams-Waterman-Patterson 2009, Horowitz 2014); and exact **SOP-19 Interpose Transfer/Obstruction Table** from `INTERPOSE_Q124.json`.
3. **Write `$HOME/Projects/expedition/track-s256-resistance-solg-lean/PREREG_Q123.md`:**
   - Track S256 / EXP-Q123: *Physical Path of Least Resistance — Pure-`Init` Lean 4 Effective Resistance, Silicon Bidirectional `SOLG`, & Fluid-Surge (`Physarum`) Proof Routing*.
   - Include all **4 falsifiable arms**:
     - **Arm A (`S256_Resistance.lean`, Pure-`Init` Lean 4):** Exact scaled-`Nat`/rational Series-Parallel Effective Resistance on finite AND-OR proof trees/DAGs (`AND` = series sum, `OR` = parallel harmonic conductance; ZERO `Float`, ZERO `Mathlib`, ZERO `sorry`, live `#print axioms` strictly `Init`-only) proving Thomson-Rayleigh monotonicity, parallel dominance (`R_or <= min R_i`), series additivity, and strict discrete Lyapunov descent.
     - **Arm B (`OptiFab` Silicon `SOLG` ODE + CMOS Mismatch Stress Test):** Clean-room bidirectional Self-Organizing Logic Gates (`AND`/`OR`/`XOR`/3-SAT) under `0%`, `5%`, `10%`, `20%` CMOS conductance mismatch + thermal noise `sigma_th`, head-to-head vs `B0` random walk, `B1` WalkSAT, `B2` DPLL unit-prop on planted & random 3-SAT (`N=10..50`, `alpha=4.26`), logging solve rate, chaos/mismatch cliff, and Q124-calibrated energy-delay product.
     - **Arm C (Series-Parallel Resistance Prover on Real Lean 4 Theorems):** Wire `M5` (`aletheia-lean-triage` `0.39 ms` `Phi_hat`) into AND-OR effective-resistance branch ranking + real `lake env lean` kernel oracle (`KG-0`: neural heuristic NEVER bypasses Lean kernel) on held-out `M5` test theorems vs `B0` BFS, `B1` syntax-length, `B2` greedy `M5`.
     - **Arm D (Fluid-Surge / *Physarum* Adaptive-Conductance & Back-Pressure — PI Insight SOP-12):** From `PI_INSIGHT_FLUID_SURGE_OPT.md` — compare Static Darcy (`p=2`), Turbulent (`p=3`), Discrete *Physarum* Erosion (`p -> 1+`, IRLS `dG/dt = |q| - gamma*G`), and Reflected Acoustic Back-Pressure on chaotic dead-end mazes (`40..80%` dead ends), exact-Q/AVX2 sparse positive LPs, and dynamic tactic-channel erosion inside Arm C (`>=15%` kernel-call reduction kill-gate or honest `NULL_RESULT`). Explicitly state Law-5 obstruction (fluids handle OR-paths & convex LPs natively, NOT non-local AND-locks without hypergraph/SOLG coupling).
   - Include R5 negative controls (scrambled weights, sign-flipped conductance, UNSAT planted contradictions -> `0%` false-SAT, disconnected graph zero-flux detection), Kill-Gates `KG-0..KG-4` + `KG-D1..KG-D4`, Law-4 `N0` baseline (Thomson 1848, Poiseuille 1840, Doyle & Snell 1984, Benamou-Brenier 2000, Tero et al. 2007, Bonifaci et al. 2012, Traversa & Di Ventra 2015/2017, Straszak & Vishnoi 2016), and exact **SOP-19 Interpose Transfer/Obstruction Table** from `INTERPOSE_Q123.json`.
4. **Append ledgers & verify safety in one command:**
   - Append `EXP-Q123` (Arms A-D) and `EXP-Q124` to `$HOME/Projects/expedition/cartography/EXPERIMENTATION_QUEUE.md` (preserving all existing lines verbatim).
   - Append ONE timestamped entry to `$HOME/Projects/expedition/verification/AUDIT_LOG.md` recording:
     (a) `S254-M5-R2-PASS` (`M5_R2_AUDIT_SUMMARY.md` SHA-256 `1ecb0a3216cf4e59`, `vibe / mistral-large-4-0` R2 blinded audit `PASS` across all 5 gates), AND
     (b) `PREREG-Q123-Q124-LOCKED` with full SHA-256 hashes of `PREREG_Q124.md`, `PREREG_Q123.md`, `INTERPOSE_Q124.json`, `INTERPOSE_Q123.json`, and `PI_INSIGHT_FLUID_SURGE_OPT.md`.
   - Run `PYTHONPATH=$HOME/Projects/expedition/publish/aletheia-s168-velocity-engine python3 -B -m aletheia audit-check "$HOME/Projects/expedition/track-s255-silicon-impedance/PREREG_Q124.md" --safety-scan` and same for `PREREG_Q123.md`. Fix any leak until both PASS.
   - Write concise `<=18` line receipt `$HOME/Projects/expedition/scratch/PREREG_Q123_Q124_RECEIPT.md` with exact SHA-256s, top SOP-19 hits, and `audit-check` results.
