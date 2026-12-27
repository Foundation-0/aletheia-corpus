# Frontier Breakthrough V2 — Breaking the Clockless Silicon Area-vs-Delay-Insensitivity Pareto Wall (Opus 5.6)

You are attacking a foundational unsolved computer-engineering bottleneck in ultra-low-power asynchronous (clockless) silicon design (`Foundation-0/silic0n`): **breaking the brutal Pareto wall between true Quasi-Delay-Insensitive (QDI) skew immunity and CMOS-competitive silicon area & switching energy!**

## The Exact Wall We Discovered (Your Starting Frontier!)
In our prior gate-level Yosys/SAT/timed-simulation benchmarks (`Foundation-0/silic0n` `#16`, `#17`, `#18`), we mapped two opposite extremes of clockless MAC silicon:
1. **Bit-Level 4-Phase Dual-Rail DI (`#16` / `#17`):** Survives **`100×` arbitrary wire/gate delay skew with ZERO faults** (enabling extreme near-threshold voltage scaling `0.35–0.5 V`, zero clock tree, temperature/radiation resilience), **BUT** suffers **`9.1×` gate/cell bloat** and only beats clock-gated CMOS energy above **`99.64%–99.83%` zeros**!
2. **Coarse-Grain 8-Lane 2-Phase NRZ Bundled-Data (`#18`, `AsyncTile-NRZ`):** Slashes area bloat to **`1.04×` CMOS** (`3,776` vs `3,762` cells) and beats clock-gated CMOS starting at **`40.94%` zeros** (25% clock-tree load) and **0%–100% zeros** (50% clock-tree load), **BUT** suffers **`362/400` silent timing failures under `100×` single-pin skew** — forfeiting the true delay-insensitivity needed for near-threshold ultra-low-voltage silicon!

*(You may inspect `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/civ_strike12_asynctile_nrz/deliverable/` for exact reference numbers, cell library definitions, Yosys/simulation harness conventions, and the exact clock-gated CMOS baseline — do NOT modify anything there!)*

## The Breakthrough Invention Mission
**Can you INVENT a genuinely new self-timed / clockless hardware architecture & encoding that SHATTERS that Pareto gap — achieving BOTH:**
1. **True Delay-Insensitivity / `100×` Arbitrary Pin-Skew Immunity (`0` silent data corruptions across adversarial `100×` randomized wire/gate skew trials — either strict QDI or exact self-checking/completion-verified zero-silent-error timing resilience!)**, AND
2. **Dramatically lower area (`<= 2.5×–3.5×` clock-gated CMOS instead of `9.1×`!) AND energy crossover well below `99.6%` zeros (targeting `<= 60%–75%` zeros at 25% clock-tree load, and beating CMOS across realistic sparse AI/signal densities at 35%–50% clock-tree load — OR unlocking an extra `2×–4×` near-threshold $V_{dd}^2$ energy multiplier ONLY possible with true delay-insensitivity!)**?

Think boldly from first principles across ALL asynchronous design paradigms (and test them against real gate-level synthesis + exact theory!):
- **Candidate mechanisms to explore, analyze, and synthesize (pick the strongest invention and prove why it wins!):**
  - **2-Phase (NRZ / LEDR) 1-of-4 or $m$-of-$n$ Constant-Weight / Sperner-Coded Arithmetic** (cutting transitions per bit by `2×–4×` vs 4-phase dual-rail because NO return-to-zero spacer phase is wasted, AND amortizing completion detection across multi-bit nibbles/words!),
  - **Completion-Amortized / Early-Done Zero-Skipping Multi-Lane QDI** (explicit zero-token bypass encoded in 1-of-5 or ternary/sparse-pulse code: zero operand consumes `~1` single wire transition across an entire 8-bit lane instead of toggling 16 dual-rail wires!),
  - **Time-Domain / Pulse-Interval / Phase-Coded Binary Computation** (inspired by sparse pulse registers: encoding multi-bit values or sparse activations via bounded pulse/edge transitions without return-to-zero overhead!),
  - **Self-Timed Bundled-Data with In-Situ Delay-Insensitive Razor/Transition-Completion Verification (Speculative NRZ + Exact Skew-Trap Stall/Replay)** — getting `~1.3×–1.8×` CMOS area while guaranteeing **ZERO silent data corruption** even at `100×` random wire skew (proving the exact difference between *QDI liveness* vs *zero-silent-error safety*!)!
- **ALSO PROVE AN EXACT FUNDAMENTAL LOWER-BOUND THEOREM (Sperner / Information-Theoretic Energy-Area-Skew Tradeoff!):**
  - What is the EXACT information-theoretic minimum number of wire transitions per $k$-bit symbol required for a delay-insensitive code (Sperner's theorem / unordered code size $\binom{n}{\lfloor n/2 \rfloor} \ge 2^k$ for 4-phase vs LEDR/phase-preserving 2-phase codes vs zero-token augmented codes)?
  - Prove how close your synthesized gate-level architecture comes to that fundamental physical transition floor, AND compute the exact near-threshold $V_{dd}$ scaling energy advantage (`E \propto C V_{dd}^2`, where clocked CMOS requires huge timing guardband margins at near-threshold $V_{dd} \approx 0.45\text{ V}$ while true QDI tracks actual delay automatically)!

## Mandatory Real Hardware Synthesis & Verification Requirements
Work inside `[REDACTED_SECRET:unix_home_path]/Projects/expedition/scratch/sprint_dec24/frontier_v2_silic0n_pareto_break/deliverable/`.
1. **Real Synthesized Gate-Level Verilog (`*.v`) + Yosys Formal Equivalence (`yosys` is installed locally!):**
   - Synthesize BOTH the exact clock-gated synchronous CMOS baseline (matching `silic0n#18` apples-to-apples!) AND your newly invented clockless MAC tile architecture into standard logic gates via `yosys` (no behavioral cheating, no hand-waved transistor counts!).
   - Formally verify functional equivalence via **Yosys SAT** (`equiv_make` / `sat`) AND verify zero combinational loops / deadlocks!
2. **Adversarial Timed Gate-Level Simulation (`100×` Skew + Realistic & Sparse Workloads):**
   - Run an event-driven gate-level timing simulator on the synthesized netlists measuring:
     - Exact cell count & area ratio vs clock-gated CMOS and vs `#16/#17/#18`,
     - Exact switching activity (transitions/MAC) across densities (`0%`, `25%`, `50%`, `75%`, `90%`, `95%`, `99%` zeros) at `0%`, `25%`, and `50%` clock-tree overhead,
     - **Adversarial `100×` single-pin AND multi-pin delay-skew torture test** (hundreds of randomized delay assignments): prove **`0` silent data corruptions** (and explicitly separate zero-silent-error vs liveness/latency impact under `100×` skew!) — directly contrasting against `AsyncTile-NRZ` (`362/400` silent failures)!
     - Negative controls (sabotaged completion tree / broken encoding / injected timing fault MUST be caught!).
3. **Exact-$\mathbb{Q}$ Information-Theoretic Frontier & Near-Threshold Energy Proof (`theory_bounds.py`):**
   - Prove the exact Sperner / transition-count lower bound for 4-phase vs 2-phase vs zero-token DI codes in exact `fractions.Fraction` / `int` (zero floats!), and quantify the exact Pareto shift achieved by your invention over `#16`, `#17`, and `#18`!
4. **Honest Reporting (`DESIGN_AND_PROOFS.md`, `FINDINGS.md` `<= 40L`, `SHA256SUMS`):**
   - Clearly document every win AND every remaining physical cost/tradeoff (`Law 2 & 4`). Zero `/home/` paths, zero internal IDs, zero em-dashes in public-ready `FINDINGS.md` / `DESIGN_AND_PROOFS.md`!
