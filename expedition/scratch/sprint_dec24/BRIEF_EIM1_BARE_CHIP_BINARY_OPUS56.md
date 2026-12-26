# EIM-1 Bare-Chip Binary, Electrical-Pulse, and Raw-Signal Framework (Pure VLSI / Coding Theory / Async Hardware Investigation + SOP-27 Why-Peel)

Scope: **100% pure computer architecture, digital logic, VLSI interconnect/power-delivery physics, asynchronous circuits, constrained-channel coding theory, and signal processing.** (Do NOT discuss or analyze ML/LLM training or inference models.)

## Context & Primary Evidence to Read
Read our verified primary artifacts in `[REDACTED_SECRET:unix_home_path]/Projects/expedition`:
1. `scratch/sprint_dec24/bronze_dial_compiler_v21/BRONZE_DIAL_V21_OPUS56_RECEIPT.md` and key files in `scratch/sprint_dec24/bronze_dial_compiler_v21/` (especially the 70/70 Lean proof, `[1,2,2,2,1]` double-buffered fetch-write sonogram, `B_sat = 6` at 2048B / `11` at 1024B / `21` at 512B, `2.25`-cycle load interference, `w = 4.5` empty-queue sink rate, Fisher `I_ww = 0`, and the **stride >= 64 XOR swizzle conflict wall**).
2. `scratch/sprint_dec24/retro_eim1/ASTRA_STAGE1B_BEYOND_CORPUS.md` and `Eim1BlitzTheorems.lean` (locate via `find` in `scratch/sprint_dec24` or `math0` worktree): dot-based timing register (`R_B = log2(lambda_B)`, `R_2 = log2(3+2 sqrt(2))`, return grid `1/g_n` with `g_n = gcd(U_n, U_{n-1}-1)`, `g_24 = 144`, Lear 1-bit parity `12641/14336`, Hume Clock rooted spanning-tree policy count `N = det L` & `2^f` unpinned orders & lift displacement `p_v = (h - d_v)_+`, golden-angle phyllotaxis wheel matching exact algebraic identities).

## Core Research Question
All EIM-1 temporal artifacts (dot timing register, Bronze Dial, Hume Clock, double-buffered fetch-write sonogram, golden-angle phyllotaxis wheel) can be interpreted directly at the **bare-chip binary / electrical-pulse / raw-signal level**:
- `dot` = electrical burst / voltage pulse / binary `1`
- `absence of dot in slot` = zero voltage / idle / binary `0`

**Steelman and adversarially falsify:** Does anything extracted from EIM-1 genuinely yield a **superior raw binary framework, electrical-pulse wire code, clockless hardware language, or chip-level schedule** compared to state-of-the-art EE/VLSI/information-theory baselines? Where does it genuinely win (with exact math + exact Python integer/Fraction/spectral/cycle-accurate simulation + optional pure-Init Lean 4 proof), and where does it collapse to a known baseline or hit a provable Shannon/physical obstruction?

## Mandatory 4-Axis Exact-Operator Test Matrix (Laws 2, 3, 4, 5 — Zero Hand-Waving, Zero Numerology!)
1. **Axis 1 — Dot-Timing Register as a Constrained Binary Line Code / Low-Power Bus Encoding:**
   - Compare EIM-1 burst-timing grammar (`R_B = log2(rho(I + 2A + ... + B A^{B-1}))`, `g_n` synchronization return grid, Lear 1-bit error-detection parity `C^perp`) head-to-head against:
     - Standard NRZ, Manchester, 8b/10b, 64b/66b, `(d,k)` RLL Shannon capacity, OOK/PPM, Bus-Invert coding, and T0 address-bus coding.
   - Measure exact: (a) **bits per channel slot** (rate), (b) **bits per electrical transition / `C V^2` switching energy** (`bits / bit-flip`), (c) **worst-case resynchronization latency** (clock-recovery run length), (d) **1-bit error detection rate**.
   - Steelman + Kill Gate: Does EIM-1 sit on or strictly beat any existing Pareto point, or is it provably dominated / isomorphic to a specific finite-state constrained channel code?
2. **Axis 2 — Golden-Angle Phyllotaxis / Sturmian Binary Pulses (`floor((n+1)/phi) - floor(n/phi)`) vs Periodic Clocks, LFSR, & Bronze Dial v2.1 Stride-64 XOR Bank-Conflict Wall:**
   - Bronze Dial v2.1 just proved that standard power-of-two XOR bank swizzles FAIL at power-of-two strides `>= 64` (2 passes at stride 64, 32 passes at stride 1024 on 32 banks!).
   - Test **golden-ratio / Fibonacci / algebraic Weyl-equidistribution (`(a*n + b) mod 32` / Coprime / Phyllotaxis / Sturmian)** mappings and binary pulse schedules against standard XOR swizzle, periodic clocks, and maximal-length LFSR on:
     - (i) **32-bank conflict count across ALL strides `1..1024`** (both power-of-2 AND non-power-of-2 strides!) — can an exact integer phyllotaxis/Fibonacci-coprime swizzle break the stride-64 XOR wall in O(1) bit-ops?
     - (ii) **Power-delivery `dI/dt` resonant droop & spectral Peak-to-Average Power Ratio (PAPR / EMI peak)** of a Sturmian `phi` pulse clock vs periodic clock vs LFSR!
3. **Axis 3 — Bronze Dial `[1,2,2,2,1]` Sonogram as a Bare-Wire Asynchronous Credit-Pulse Micro-Language:**
   - Model `[1,2,2,2,1]` directly as a 2-wire binary pulse protocol (`issue_pulse`, `retire_pulse`) with credit cap `C <= 8` and Law S2's `2.25`-cycle interference + `w = 4.5`-cycle empty-queue sink penalty.
   - Prove or falsify the **exact optimal binary pulse pattern** (minimizing empty-queue stalls + peak instantaneous current `dI/dt` + total cycles per tile).
4. **Axis 4 — Hume Clock (`N = det L`, `2^f` orders, `p_v = (h - d_v)_+`) as Delay-Insensitive (DI) / Clockless Event Logic:**
   - Compare exact formal equivalence with Marked Graphs / Muller C-element pipelines / NULL Convention Logic (NCL) / Elastic Circuits (Carloni latency-insensitive protocols). What concrete hardware synthesis win (if any) does `p_v = (h - d_v)_+` + `det L` unlock over standard static timing analysis (STA) and retiming (Leiserson-Saxe)?

## Mandatory SOP-27 Recursive "Why?" Peel (T1-T4 False-Bedrock Sieve!)
Peel EVERY genuine survivor AND EVERY obstruction layer-by-layer to certified mathematical/physical bedrock (stopping strictly at proven Shannon, number-theoretic, circuit-timing, or Fisher-information bounds — zero metaphysics!).

## Deliverables (Write inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/eim1_bare_chip_binary/`)
1. `eim1_bare_chip_sim.py` (stdlib + exact `int`/`Fraction`/`math`, `0` bare `assert`s, `3x R4` deterministic parity `-I -B`, `-I -O -B`, `-I -B -W error`, ZERO GPU!).
2. `EIM1_BARE_CHIP_BINARY_ANALYSIS.md` (full results table, exact proofs/obstructions, honest Law-4 novelty `N0`/`N1`/`N2` tags, SOP-27 Why-Peel to bedrock).
3. `SHA256SUMS` + concise `EIM1_BARE_CHIP_OPUS56_RECEIPT.md` (`<=30L`, exact numbers, verdicts per axis, `3x R4` SHA-256).
Do NOT run GPU commands, do NOT push git, do NOT modify files outside `scratch/sprint_dec24/eim1_bare_chip_binary/`.
