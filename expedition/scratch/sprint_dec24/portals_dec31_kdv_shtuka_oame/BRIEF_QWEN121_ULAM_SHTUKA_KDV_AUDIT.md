# Blinded Independent Pure-Mathematics Referee Report: Shtukas over Spec Z, Moving-Leg Arithmetic Shtukas, and Integral KdV Obstructions

You are an independent pure mathematician refereeing four read-only files in the current directory:
1. `manuscript_u_spec_z.txt` (60pp manuscript: *Shtukas over Spec Z*).
2. `manuscript_c_moving_legs.txt` (32pp manuscript: *Arithmetic Shtukas with Moving Legs and Arithmetic Descent*).
3. `review_a_report.md` (an earlier referee report auditing both manuscripts and proving three self-contained finite exact theorems: I. Frobenius rank-test defect over finite chain rings; II. Sharp L+1 iterate bound for moving legs; III. Exact modular kernel `N / gcd(N, m(m-2)!)` of the stationary Darboux KdV cusp `P^2 = L^3`).
4. `verify_review_a.py` (exact integer/rational verification script accompanying `review_a_report.md`).

IMPORTANT READING DISCIPLINE: Read files in `<=450`-line slices (or targeted line ranges around cited line numbers!) so nothing is ever truncated!

## Referee Mission (Read-Only — Output Full Structured Report Directly!)
Start your response with a single-line header:
`VERDICT: CONFIRMED_SOUND | PASS_WITH_FIXES | GAP_FOUND | COUNTEREXAMPLE_FOUND | P0: <n> | P1: <n> | P2: <n>`

Perform a rigorous, independent pure-mathematics cross-examination of BOTH the audit claims AND the three newly proved theorems in `review_a_report.md` + `verify_review_a.py`:
1. **Cross-check Review A's Refutations of `manuscript_u_spec_z.txt` (U):**
   - Check the exact cited line ranges in `manuscript_u_spec_z.txt`: §10 (L2013-2118), §12 (L2512-2515, split prime 3 in Q(sqrt(-5)) refutation), Def. 13.3 (L2655-2685), §16 (L3378-3471).
   - Are Review A's counterexamples/gaps mathematically accurate and fair, or did Review A misread any hypothesis in U?
2. **Cross-check Review A's Refutations of `manuscript_c_moving_legs.txt` (C):**
   - Check the exact cited line ranges in `manuscript_c_moving_legs.txt`: Prop. 2.7 (L406-418), Prop. 3.6 & Cor. 3.10 (L637-736), Thm. E(3) & Thm. 8.7 (L243-246, L1729-1758, `p=2, D=1` counterexample).
   - Confirm or refute each of Review A's gap claims directly against the raw text of C!
3. **Adversarial Proof Audit of Review A's Three New Exact Finite Theorems (Part 3 of `review_a_report.md` + `verify_review_a.py`):**
   - **Theorem I (Frobenius defect over finite chain rings):** Independently re-prove or find a counterexample/edge case (e.g., non-commutative vs commutative chain rings, degenerate rank/length, `r=0`, `r > rank`, edge cases in the proof).
   - **Theorem II (Sharp `L+1` iterate bound for moving legs):** Check every quantifier, boundary case (`L=0`, `L=1`, cyclic wrap-around), and exactness of both upper bound and sharp lower-bound witness.
   - **Theorem III (Stationary Darboux KdV cusp `P^2 = L^3` modular kernel `N / gcd(N, m(m-2)!)` for `m >= 2`):** Independently compute the Laurent-polynomial action for small `m = 2, 3, 4, 5, 6` and verify the exact leading/all-coefficient gcd formula over `Z/NZ`! Check whether the formula holds for ALL `m >= 2` and ALL `N >= 1`, or if there is any prime-power/divisibility exception (e.g. `m=2`, `m=3`, small primes `2, 3`, non-leading terms having smaller gcd)!
4. **Verifier & Packaging Recommendation:**
   - Audit `verify_review_a.py` (in `<=450`-line slices) for any tautology, missing edge case, or hidden float.
   - State clearly which of Theorems I, II, III (and which refutations of U and C) are 100% airtight and strongest to package into a standalone verified public study!
