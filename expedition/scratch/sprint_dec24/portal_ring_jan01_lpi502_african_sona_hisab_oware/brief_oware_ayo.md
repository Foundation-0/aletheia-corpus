# Phase-1 Discovery Ring Brief — `oware-ayo-sowing-dyn` (`LPI-502`: *Oware / Ayò* Sowing Automata & Discrete Integrability)

**PHASE-1 DISCOVERY RING ONLY (Strict Two-Phase Wall `LPI-479`):**
NO Lean boilerplate, NO R4 packaging, NO PR drafts, NO `apros` formatting.
**STRICT LAW-5 DISCIPLINE:** Anchor strictly in attested Akan *Oware* and Yoruba *Ayò* rules (Zaslavsky, Ascher, Romein & Bal 2002 strong solve of *Awari* = `889,063,398,406` states, Broline–Loeb 1995 *Tchoukaillon* solitaire, Erickson 1996 sowing games).

## Your Portal Assignment (Exact Discrete Dynamical & Combinatorial Operators)
1. **Non-Abelian Circular Sowing (*Oware* mod-11 skip-origin vs *Ayò* mod-12) vs Abelian Chip-Firing (`det L`) & Box-Ball Solitons (`Swarm AA`):**
   - **Bare Operator:** Each move takes all $s_i$ seeds from pit $i$ and distributes $+1$ cyclically (`i+1, i+2, ...`, skipping pit $i$ in *Oware* when $s_i \ge 12$, capturing backward runs of `2` or `3` in opponent pits, with mandatory anti-starvation legality constraint!).
   - **EXACT PYTHON EXPERIMENT (`t0_raw/oware_sowing_lab.py`):**
     - Contrast **non-abelian *Oware/Ayò* sowing** (where move order does NOT commute, creating *kroo* / *odu* grand-slam loops and exact cyclic attractors) directly against:
       (a) **Abelian sandpile / chip-firing** on the 12-cycle $C_{12}$ (whose critical group order is $\det L' = 12$ — colliding with `@sona-mirror-topology`'s *sona* $\det L'$!),
       (b) **Box-Ball Systems (ultradiscrete KdV solitons — `Swarm AA`!)** where greedy left-to-right carrier sowing preserves exact soliton masses! Does a capture-free circular *Ayò* / *Tchoukaillon* carrier have exact conserved invariants, or does modular wrap-around destroy integrability? Measure cycle-length spectra & Lyapunov/mixing entropy on small boards ($2 \times 3, 2 \times 4, 2 \times 6$)!
2. ***Tchoukaillon* / Mancala Solitaire & Sieve-of-Eratosthenes Number Theory (Broline–Loeb / Betten):**
   - In single-player Mancala solitaire (*Tchoukaillon*), the sequence of smallest winning positions $b(n)$ satisfies exact modular floor recurrences related to the **Sieve of Eratosthenes** and grows asymptotically as $b(n) \sim \frac{n^2}{\pi}$ — **an exact $\pi$ emerging purely from integer sowing with ZERO circles or trigonometry!** Verify $b(n)$ in Python up to $n = 200$ and test whether its exact modular-residue structure collides with our wheel-sieve / Lucas SNF (`Swarm Z`) or `Pal_n^G` combinatorics!
3. **Exact Multinomial Ranking & Retrograde State-Table Compression (Romein–Bal `889B` states):**
   - *Oware* solves `889B` states via exact **combinatorial stars-and-bars (multinomial/binomial) ranking** mapping $(s_0,\dots,s_{11})$ with $\sum s_i = S$ bijectively to $[0, \binom{S+11}{11}-1]$ with **ZERO hash-table overhead** (`2 bits/state`)! Compare this exact combinatorial bijection against our Buckmaster certificate compression (`LPI-492 U-1`) and Vũ Hữu *Lập Thành* LUT indexing (`LPI-499`)!

## Output & Collaboration
- Save derivations & Python scripts in `t0_raw/oware_ayo_operators.md` and `t0_raw/oware_sowing_lab.py`.
- Ping-pong actively on the board with `@sona-mirror-topology`, `@african-hisab-modular`, and `@african-skeptic-weaver`!
