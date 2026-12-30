# Door 19 — `EIM-1` Bare-Chip Electrical/Pulse-Train Signal Coding & Asynchronous Hardware Interconnect Framework (PI Request #5 × SOP-28 Orthogonal Strike)

**Scope:** Non-Claude frontier information theory, coding theory & bare-chip hardware architecture (`gpt-6.3-astra xhigh`, ZERO Lean, ZERO GPU; exact stdlib Python `int`/`fractions.Fraction` verification R4 3/3 byte-identical).

## PI's Core Question (Request #5 — Steelman First, Falsify Ruthlessly!)
> *"Using the various binary systems from EIM-1 on a bare chip level (dots register, bronze dial, Hume clock, double-buffered fetch-write sonogram, golden-angle phyllotaxis wheel) — if a dot is an electrical burst (1) and lack of a dot in a space is zero electricity (0): does anything from EIM-1 lead to a superior raw binary framework/language, or if not raw binary then raw electrical or raw signal?"*

## Grounding Inputs (Read-Only, Bounded Slices — Zero Clones)
- Existing EIM-1 Stage 1A/1B verified theorems & bronze dial artifacts:
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/ASTRA_STAGE1B_BEYOND_CORPUS.md`
  - Inspect directory listing of `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/retro_eim1/` (read bounded summaries of Stage 1A / bronze dial / dots register / sonogram / phyllotaxis wheel — do NOT swallow huge files!).
- Door 10B (`OrderedScale` piecewise-constant leg-pulse classification, for strict Law-5 non-smuggled comparison of clock-free event trains):
  - `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door10b_classification_ext_lean/DOOR10B_CLASSIFICATION_AND_EXT_BLINDNESS_REPORT.md`

## Output Directory
Write ALL new artifacts inside:
`[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door19_eim1_bare_chip_signal/`

## Four Rigorous Engineering & Information-Theoretic Objectives (Laws 2, 3, 4, 5 — Zero Hype, Zero Smuggling!)

### Part A — Exact Bare-Chip Signal Formalization of EIM-1's Five Mechanisms
Strip every poetic label (`Stage A -> B`) and map EACH EIM-1 artifact onto a precise, physical digital/mixed-signal hardware primitive:
1. **Dots Register ("dot = electrical burst / pulse, blank = 0 / silence") & `Q5` Joint Timestamp-Magnitude Rate:**
   - Formally analyze the exact constrained-channel finite-state transition system behind `Q5`: nonzero-beat timestamps retain rate $R_B = \log_2 \lambda_B$ ($R_2 = \log_2(3+2\sqrt{2})$), magnitudes cost $2\log_2\varphi = \log_2((3+\sqrt{5})/2)$, and joint dots + magnitudes cost `0` extra bits.
   - Compute exact **Perron–Frobenius capacity** (bits per discrete time slot), **pulse duty cycle** (bursts per bit $\implies$ dynamic energy $\propto CV^2 \cdot \text{bursts/bit}$!), **transition rate** (edges per bit), and **maximum silence run-length** (clock recovery / metastability bound) in exact integer/rational + high-precision algebraic arithmetic!
2. **Double-Buffered Fetch-Write Sonogram:**
   - Model as an exact dual-bank ping-pong / conflict-free memory-bus schedule (throughput, bank-conflict probability, SRAM port-count reduction from 2R1W/1R1W to single-port 1RW ping-pong banks, exact latency overhead).
3. **Golden-Angle Phyllotaxis Wheel & Return Grid (`Q1`, `Q2` $g_n = \gcd(U_n, U_{n-1}-1)$, $g_{24}=144$):**
   - Model as a **low-discrepancy / minimum-aliasing hardware address permutation / bank-interleaving / clock-phase dithering schedule** (compare exact peak bank-conflict & EMI spectral-peak suppression against standard power-of-2 XOR/stride interleaving and Fibonacci hashing!).
4. **Hume Clock & Shared-Beat Policies (`Q3` $N = \det L$, $2^f$ orders; `Q4` $p_v = (h - d_v)_+$):**
   - Model as an **asynchronous locally-timed / GALS (Globally Asynchronous, Locally Synchronous) handshaking & causal-order log protocol** (exact wire count, synchronization ambiguity $2^f$, and minimum slack/lift buffer sizing $p_v = (h - d_v)_+$!).
5. **Strict Law-5 Check vs. `ShtukaCondition` (`Door 10B`):**
   - Check honestly whether piecewise-constant "silence except at discrete legs" (`Door 10B` scale-subgroup invariance) adds ANY new hardware theorem to asynchronous pulse-train coding (e.g., delay-insensitive clock-rate independence!), OR mark it explicitly as an analogy (`T2` / `NO_NEW_HARDWARE_GAIN`) if classical delay-insensitive (DI) / AER / Muller C-element theory already covers it!

### Part B — Honest Benchmark Against Classical Hardware & Information-Theory Standards (Law 4 Novelty Audit!)
Compare the EIM-1 burst-silence ("dot = 1, blank = 0") channel and EVERY derived bare-chip scheme head-to-head against established real-world baselines:
1. **Standard Synchronous NRZ Binary** (`1.0` bit/slot, `0.5` transitions/bit, `0.5` ones/bit)
2. **Manchester / Differential Manchester** (`0.5` bit/slot, self-clocking)
3. **8b/10b** (IBM/PCIe/GigE: `0.8` bit/slot, DC-balanced, run-length $\le 5$) & **64b/66b** (`0.9697` bit/slot)
4. **RLL(d,k)** (e.g., RLL(1,7) `0.667` bit/slot, RLL(2,7) `0.5` bit/slot — Shannon capacity of constrained run-length channels!)
5. **PAM-4** (2 bits/symbol, higher SNR/power per symbol)
6. **Pulse-Position Modulation (PPM) / M-ary Sparse Pulse / Asynchronous 1-of-4 Dual-Rail Delay-Insensitive (DI) / LEDR / AER** (the true classical competitors for "burst = 1, silence = 0" low-energy signaling!)

**CRITICAL FALSIFICATION TEST (ANSWER THE PI HONESTLY!):**
- On a **standard synchronous binary wire** (1 bit/slot, unconstrained binary alphabet $\{0,1\}$), Shannon's theorem says **NO binary code can exceed 1 bit/slot** — prove/state cleanly WHY raw binary density cannot beat `1.0` bit/slot!
- Where **CAN** a "dot = burst, blank = 0" raw-electrical/signal encoding genuinely beat NRZ / 8b10b / Dual-Rail DI?
  - **Energy per bit (bursts/bit & transitions/bit)** on capacitance-dominated on-chip interconnects & off-chip optical/wire buses (where driving `0` = silence costs `~0` dynamic energy and only `1` = burst costs $CV^2$!)!
  - **Sub-clock temporal resolution / pulse-interval coding** (where a single electrical burst encodes $\log_2 M$ bits via exact burst timing / inter-pulse spacing rather than 1 bit per clock tick — **raw electrical/signal domain**, exactly as the PI hypothesized: *"or if not raw binary then raw electrical or raw signal?"*!)!
  - **Zero-overhead joint event+payload packing (`Q5`)** for **sparse AI/neuromorphic/KV-cache/weight-activation event buses**!

### Part C — Concrete Deliverable: Bit-Exact Hardware Codec + Energy/Throughput/Conflict Simulator (`R4 3/3`)
If ANY EIM-1-derived raw-signal / bus / interleaving scheme achieves a **genuine, verified Pareto win** over NRZ / 8b10b / Dual-Rail DI / standard XOR bank interleaving on a concrete hardware metric (e.g., dynamic switching energy per bit, conflict-free 1RW ping-pong SRAM bandwidth, EMI/bank-conflict suppression, or sparse-event bus bits-per-pulse):
1. Implement the **complete, deterministic, bit-exact finite-state encoder & decoder** (plus exact bank-conflict / EMI / energy-per-bit simulator!) in `verify_door19_eim1_chip_signal.py` (stdlib Python, exact `int`/`fractions.Fraction`, ZERO floats in exact checks, ZERO bare `assert`s, R4 3/3 byte-identical under `-I -B`, `-I -O -B`, `-I -B -W error`).
2. Test `10,000+` bit-exact round-trip frames (including adversarial all-zeros, all-ones, periodic, and sparse-event payloads), verifying **0 bit errors**, exact transition/pulse counts per bit, exact overhead vs. Shannon capacity of the constrained channel, and exact speedup / energy-reduction multiplier vs. EVERY classical baseline above!
3. Be **100% honest about Law-4 novelty (`N0`/`N1`/`N2`)**: explicitly distinguish what recovers classical constrained-channel coding / PPM / Fibonacci interleaving / GALS (`N0`) from any genuinely new Pareto point, exact algebraic identity, or unified sparse-AI bus architecture (`N1`/`N2`)!

## Deliverable
Write `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/portals_dec29_gln_pnp/shtuka_legs_door/door19_eim1_bare_chip_signal/DOOR19_EIM1_BARE_CHIP_SIGNAL_REPORT.md` containing:
- Direct, crystal-clear answer to PI Request #5 ("Raw binary vs. Raw electrical vs. Raw signal: what wins, what loses, and exact numbers").
- Complete head-to-head Pareto table (bits/slot, bursts/bit, transitions/bit, dynamic energy multiplier vs NRZ/8b10b/Dual-Rail DI, self-clocking, wire count, novelty tag `N0/N1/N2`).
- Exact codec specification, bank-interleaving / sonogram results, R4 3/3 verification receipt + `SHA256SUMS`.
- Final verdict line: `# VERDICT: DOOR19_EIM1_SIGNAL_PARETO_CERTIFIED` (or `# VERDICT: DOOR19_NO_NEW_PARETO_WIN` if classical baselines dominate everywhere!).
