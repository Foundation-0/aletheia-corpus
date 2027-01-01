# Phase-0 Adversarial Guillotine (`LPI-490`) — Independent Cross-Family Audit of Faraday Pilot 0A

You are an adversarial mathematical & dynamical-systems falsifier + prior-art auditor (DIFFERENT model family from the miner!).
Read `./FARADAY_PILOT0A_ANOMALIES.md` and the three standalone reproducers (`miracle_1.py`, `miracle_2.c`, `miracle_3.c`).

## MISSION — TRY TO KILL OR PROVE ALL THREE MIRACLES
For EACH of Miracle 1 (Signed-flow rotation law), Miracle 2 (Unique quadratic transient `(L-1)^2+1`), and Miracle 3 (Binary recurrent-edge rigidity):
1. **Independent Replay + Stress Test:** Run `./verify.sh`, then write your OWN independent C/Python test script (`guillotine_pilot0a.py` or `.c`) that pushes BEYOND the miner's bounds:
   - **Miracle 1:** Test adversarial/non-grid inputs (irrational/rational/negative/skew/degenerate/higher-dimension $d \le 128$, odd/even $d$, perturbation of the nonlinearity or sign pattern). Can you break the rotation law OR derive the exact closed-form algebraic mechanism (e.g., exact hidden symmetry, involutive/piecewise-linear reduction, Lyapunov/monotonicity collapse, or genuine new integrable discrete flow)?
   - **Miracle 2:** Analyze the exact ternary rule producing max transient $(L-1)^2 + 1$. Is it a known cellular automaton / sandpile / sorting / solitaire / traffic / firing-squad / box-ball system in disguise, OR a genuinely new exact extremal transient family? Can you PROVE the $(L-1)^2+1$ formula analytically for ALL $L \ge 4$ (or find a counterexample seed at $L=16$ or $L \ge 4$)?
   - **Miracle 3:** Analyze the exact pair of 5-input binary rules sharing identical Hamming-changing recurrent transitions through $L=24$. Why do their recurrent sets differ while their active edges coincide? Is there a simple bitwise/conjugacy/complement/shift identity explaining it (`KILLED_TRIVIAL`), OR a genuine non-trivial equivalence?
2. **Honest Novelty & Triviality Classification (per Miracle):**
   Assign each Miracle ONE hard tag:
   - `GENUINE_UNNAMED_DISCOVERY` (non-trivial, survives scale/adversarial attack, NOT a disguised textbook identity)
   - `PROVED_CLEAN_THEOREM_CHECK_PRIOR_ART` (clean exact theorem; state closest known literature/object honestly!)
   - `KILLED_TRIVIAL` (give the 2-line trivial explanation!)
   - `FALSIFIED` (give the exact minimal counterexample!)
3. Write a concise, razor-sharp report (`<=160` lines) to `./GROK_GUILLOTINE_PILOT0A.md` with an explicit top-line verdict table for Miracles 1, 2, 3 and an overall Pilot 0A recommendation (`ESCALATE_PHASE0_TO_60_30_10`, `ITERATE_PHASE0_WAVE2`, or `KILLED_ALL`).
