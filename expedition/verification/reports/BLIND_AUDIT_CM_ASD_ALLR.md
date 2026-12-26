# BLINDED EUROPEAN INDEPENDENT AUDIT — CM/ASD Congruence Track (ALLR)

Scope: `track1a_cm_asd/` — CM congruences for the step-3/step-4 Bala sums, exact locus at p=5, and the Lean-certified algebraic core (`CmAsdCore.lean`).

## Overall Verdict: PASS_WITH_MINOR_NOTES

## Blocking issues: NONE

## Independent probe output (exact)

Run of the independent verification script, exit code RC=0, elapsed 12.1s, `SUMMARY: 13/13 passed`:

```
traces a_p(x^3+1): {5: 0, 7: -4, 11: 0, 13: 2, 17: 0, 19: 8}  a_p(x^3-x): {5: -2, 7: 0, 11: 0, 13: 6, 17: 2, 19: 0}
PASS inert p=5,11 for s=3
PASS inert p=7,11 for s=4
PASS Thm1 edge grid: v_p(Q_a D_r) >= 2r-1 on 61 cases []
PASS Thm1 sharpness p=m=13,n=5,s=3 orders==[3,5,7,9] [3, 5, 7, 9]
PASS Thm1 sharpness p=m=13,n=5,s=4 orders==[3,5,7,9] [3, 5, 7, 9]
PASS s=6 p=7 traces distinct (a=-4,b=4, a!=b)
PASS Thm2 product orders at r=4,5 == [6,8] [6, 8]
PASS Thm2 2r-1 fails at r=4 (order 6 < 7)
PASS Thm2 no common trace mod 49: m=1->10, m=2->38 {1: 10, 2: 38}
PASS Thm3 p=5 locus s=1..6 (centers, m=-1 s-dependence, boundary depth) []
PASS inert staircase p=5,s=3,m=n=1 r=2..7 == floor(5r/2)-2 [3, 5, 8, 10, 13, 15]
PASS inert Q2Q1 >= 3r-4 at p=5,s=3 [8, 11, 14, 17]
PASS inert floor(5r/2)-2 holds on sweep p=7,11 []
```

Corroborating artifacts: `lean.log` — build succeeded, `leanchecker --fresh RC=0`; `replay.log` — negative controls, Cartier-coefficient and one-digit-children checks all PASS with matching SHA-256 hashes across `.log/.opt/.warn`; independent checker output `leanchecker RC=0`.

## Minor / scope notes

1. **Lean vs prose proof boundary.** `track1a_cm_asd/CmAsdCore.lean` (122 lines) certifies only specified algebraic steps — 12 theorems, of which 7 depend on no axioms (`signedFilters`, `rootCheck`, `failureDigit`, `radiusDigit`, `shiftFactor`, `allRoots`, `twistTerms`) and 5 depend only on `[propext]` (`chooseShift`, `scaled`, `split`, `reduceStep`, `poisson`), i.e. `7 [] + 5 [propext]`. No `sorry`, no custom axioms. The analytic content of Theorems 1–3 (Cartier operator, p-adic weights, eta-quotient/Frobenius input) lives in the prose of `track1a_cm_asd/FINDINGS.md` and is not machine-checked.
2. **`poisson` constant-mode scope.** The Lean `poisson` theorem verifies the constant-mode numerator identity only; it does not by itself prove the full `P F = -4y` factorization, which is established in prose in FINDINGS.md §1.
3. **Empirical conjectures, clearly labeled as such.** The inert-prime staircase `floor(5r/2)-2` and the bound `Q_a^(2) Q_a^(1) >= 3r-4` in `probe_inert_digit.py` are labeled empirical conjectures supported by the probe sweeps (p=5 staircase r=2..7; p=7,11 sweep; Q2Q1 at p=5,s=3), not proved theorems.
4. **Sharpness confirmed, not just bounds.** The probe confirms Thm1 sharpness at p=m=13 (orders exactly [3,5,7,9]) and the failure of the `2r-1` exponent for the Thm2 product at p=7, r=4 (order 6 < 7), matching the prose claims.

## Law-4 novelty & scope rating: N1

The results are genuine, non-obvious p-adic congruences (Thm1 at `2r-1`, Thm2 product at `2r-2` with demonstrated sharpness, exact Thm3 locus at p=5), independently reproduced by a blinded probe (13/13) and partially machine-checked with a clean axiom footprint. N1 rather than N2 because the central analytic steps remain prose-only and two supporting statements are empirical conjectures.

## Prerequisites before Paper v3 or Palomar submission

- Machine-check or externally verify the analytic core beyond the 12 algebraic lemmas in `CmAsdCore.lean` (Cartier/weight reduction, eq. (2)–(3) of FINDINGS.md).
- Either prove or explicitly label as conjecture the inert-prime staircase `floor(5r/2)-2` and `Q_a^(2) Q_a^(1) >= 3r-4`.
- State the `7 [] + 5 [propext]` axiom boundary and the `poisson` constant-mode scope in the paper's verification appendix.
