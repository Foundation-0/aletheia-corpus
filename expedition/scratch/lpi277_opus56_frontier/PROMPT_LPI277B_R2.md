# Round 2 Continuation: Positive & Negative Square Energy (Elphick-Farber-Goldberg-Wocjan)

## Environment Rules (Strict)
- Stay strictly inside your current working directory. Do NOT inspect parent directories, do NOT run `ls ..`, and do NOT use WebSearch or WebFetch.
- Every numerical claim must use exact integer (`int`) or exact rational (`fractions.Fraction`) arithmetic, or compiled C++ (`g++ -O3 -std=c++20 -Wall -Wextra -Werror`) with exact integer arithmetic. Zero floating-point tolerances in proofs or certifications.
- Do not use em dashes or en dashes anywhere in reports or code comments.
- Lean 4 file must compile standalone with `lean` using ZERO imports (`0` Mathlib, `0` Std), ZERO `sorry`, ZERO `axiom`, and ZERO `native_decide` or `ofReduceBool`. Verify with `#print axioms`.

## Pick Up Where Round 1 Left Off
Your Round 1 work is already in `work/` (`common.hpp`, `blowup.cpp`, `blowup.log`, `edgelemma`, `dual.cpp`, `dual.log`, `exhaustive9.log`, `exhaustive10.log`, `joins.log`). Inspect your existing files in `work/` first and drive straight to complete, airtight mathematical proofs and deliverables!

## Round 2 Priorities (Finish Everything Cleanly Within 900s)
1. **Prove Your Breakthrough Join & Cone Theorems Completely (Aim for Genuine New Unconditional Theorems!):**
   - You observed that joins $G_1 \vee G_2$ with **no dominating vertex** satisfy $s^-(G_1 \vee G_2) \ge n$ (strictly stronger than the $n - 1$ conjecture, with equality at $C_4$!), and you found a reduction from general joins to the **cone case** (a graph with a dominating vertex $w$) plus the **dominating-vertex edge inequality**!
   - Push this ALL THE WAY TO A COMPLETE RIGOROUS PROOF:
     (a) Prove unconditionally that EVERY join $G_1 \vee G_2$ (check exact cases: both $|V_i| \ge 2$ with no dominating vertex $\implies s^- \ge n$? What about cones $K_1 \vee H$ — can you prove $s^-(K_1 \vee H) \ge n - 1$ AND $s^+(K_1 \vee H) \ge n - 1$ for ALL graphs $H$?!)
     (b) Check the **positive square energy** $s^+(G)$ too: in `blowup.log` you saw $\min (s^+(G) - (n-1)) = 3 - \sqrt{5} \approx 0.7639320225$ for non-trees (attained at $C_5$?) while $s^-(G) - (n-1) \to 0$ along non-tree non-complete stars with a $K_2$ attached to a leaf! Can you PROVE an exact sharp theorem on $s^+(G)$ or $s^-(G)$ for cones, joins, cographs, split graphs, threshold graphs, or non-tree graphs, or prove the exact continuous blowup infimum?
     (c) Check the **Bollobas-Nikiforov $\omega \ge 3$** side too (in `blowup.log` you saw max BN ratio $= 1$ attained on a weighted $K_4$-like / multipartite structure — state exact equality characterization and proved theorem!).
2. **Exact Zero-Float Certification:**
   - Ensure every finite verification (exhaustive $n \le 10$ or exact rational edge/dual/join inequalities, counterexample checks, equality witnesses like $C_4$, $C_5$, and star+$K_2$ sequence approaching $s^- - (n-1) \to 0$) is backed by exact `int`/`Fraction` arithmetic or exact-integer Sturm/inertia C++ certification with zero float reliance in the proof!
3. **Deliver All Three Required Final Artifacts (MUST ALL EXIST AND PASS BEFORE EXIT):**
   - `SquareEnergyBounds.lean`: standalone Lean 4 (`0` imports, `0` `sorry`, `0` custom axioms) formally proving your core algebraic/moment/interlacing/join-reduction/quadratic inequalities and exact small-graph spectral bounds, with `#guard_msgs in #print axioms` checks. Confirm `lean SquareEnergyBounds.lean` exits 0 with zero output.
   - `verify_square_energy.py`: exact `int`/`Fraction` verifier (zero floats, zero bare `assert`s) rechecking all proved algebraic inequalities, dual certificates, equality cases ($C_4$, $C_5$, complete multipartite, stars, joins), and asymptotic families. Confirm byte-identical stdout across `python3 -I -B`, `python3 -I -O -B`, and `python3 -I -B -W error`.
   - `REPORT_SQUARE_ENERGY.md`: complete, self-contained mathematical report with full rigorous proofs of every theorem, exact tables, certified scope, and honest statement of any remaining open boundaries.
