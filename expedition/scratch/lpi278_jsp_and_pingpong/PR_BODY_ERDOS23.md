Adds `studies/erdos23-odd-girth-7-sharp/`: a Lean 4 proof of the k = 3 case of Erdős's 1986 odd-girth bipartization conjecture (Conjecture 14.12 in Füredi and Simonovits, arXiv:1306.5167; also [Erdős problem 23](https://www.erdosproblems.com/23)).

D₂(G) is the fewest edges whose removal makes G bipartite. For simple graphs on N vertices, proved in `Erdos23EndToEnd.lean`:

* `erdos_odd_girth_7_bipartization`: no triangle and no 5-cycle (odd girth at least 7) gives D₂(G) ≤ N²/49.
* `c7_blowup_sharp`: the balanced 7-cycle blow-up has D₂ = m² = (7m)²/49 for every m, so the bound is sharp.
* `erdos23_low_c5_bipartization`: triangle-free with at most N⁵/60000 five-cycles gives D₂(G) ≤ N²/25.

The triangle-free conjecture itself stays open, as does k ≥ 4.

**Checks.** The Lean file has zero imports, no `sorry` and no `native_decide`. It compiles on Lean 4.36.0 and 4.37.1, `leanchecker --fresh` passes, and the only axioms are `propext`, `Classical.choice` and `Quot.sound`. `verify_erdos23.py` re-checks the certificates with exact rationals and no floats, and gives identical output under three interpreter modes.

It also verifies a 38-weight order-six flag obstruction (3728561333/80150983996 > 93/2000); that part is not in Lean.

**Prior work.** I scanned 104 works citing Füredi and Simonovits, plus the arXiv paper, erdosproblems.com/23, Erdős, Faudree, Pach and Spencer (1988) and Balogh, Clemen and Lidický (2021), and found no proof of either result. A scan can miss papers, so this is not a priority claim.

The report, `REPORT_ERDOS23.md`, was revised after an independent review. It now matches the verifier's flip-budget formula and states exactly which parts are checked in Lean, in Python, or not at all.
