# Claims Ledger — `CutSplitSA3`

- **Author:** Alexander Stephen Donahue (`ORCID: 0009-0006-8168-9648`), Independent Researcher, Spokane, Washington, USA
- **Status:** Preprint (not peer reviewed). Erdős Problem #142 remains **OPEN**.
- **Scope:** Anomalies #14, #27, #28, and #36 (High-Strangeness Frontier of Erdős Problem #142)

| ID | Claim | Verification Source | Status |
|---|---|---|---|
| C1 | Unconditional all-Nat universal cut bound 40*(r(x) + r(y)) <= 71*r(x+y) (L_j <= 31/40 = 0.775 < 4/5) via self-contained 54-part doubling mesh 160*r(N) <= 137*r(2N) and 6-regime offset chain | Lean 4.35.0 kernel (`doubling_mesh`, `universal_cut_thirty_one_fortieths`, `strictly_beats_pair_and_dossier2`) | Kernel-proved |
| C2 | Rational recurrence with cut cap 31/40, intercept 71/40 and coefficient 337/50 multiplying the sum of 2d/(4−d) | `nonlinear_telescoping_337_50` | Kernel-proved |
| C2a | Same upper bound for actual closed interval shells and logarithmic density loss | [IntervalBridge.interval](interval/IntervalBridge.lean) | Lean 4.35.0 with Mathlib |
| C3 | Universal nonlinear lower bound C >= 19897/2960 (~6.72196) for EVERY function Phi : Rat -> Rat at cap 31/40, plus universal scalar intercept tightness theorem showing 1 + alpha is sharp over ALL slopes C >= 0 | Lean 4.35.0 kernel (`universal_nonlinear_lower_bound_31_40`, `scalar_intercept_tightness`, `strict_wave3_dyadic_separation`) | Kernel-proved |
| C4 | Exact 12-triple zero-sum cancellation in refined.mjs (explaining 57%/71% primal SA_3 gap unlocks) and exact integer L_3^+(Z_23) <= 23A/B < 6.025724 < 6.920849 <= L_2^+(Z_23) separation | Lean 4.35.0 kernel (`sa3_refined_12triple_and_gap_exact`, `lasserre3_z23_strict_separation`, `wave3_dyadic_slope_and_intercept_world_records` — ALL ZERO AXIOMS []) | Kernel-proved (zero axioms) |
| C5 | Independent pure-stdlib Python verification of phi3 on 10,201 exact rational pairs, negative control C=6.70 rejection, SA_3 sums, and L_3^+(Z_23) exact integers | Independent Python oracle (`scripts/verify_cut_split_sa3.py`) | Computationally cross-checked (100% match) |

## Interval applications

| ID | Claim | Evidence |
|---|---|---|
| C6 | For actual maxima, the block sum is at most 71/40 plus 337/50 times the logarithmic drop. | [IntervalBridge.interval](interval/IntervalBridge.lean) |
| C7 | For every k at least 3 and every block, the sum lies between the drop and 94417/56100 plus 14 times the drop. | [Forward.block](interval/Forward.lean) |
| C8 | The zero-drop block from 8 to 16 gives a necessary intercept of at least 3/5 at k = 3. | [Exhaustive enumeration](interval/check_small.py) |

The [rounded cuts result](https://github.com/0thernes/erdos-142-frontier-dossier/tree/1f2ce09541a1b9e1afd17f9238d99274e04bd152/lab/rounded_cuts) is an imported theorem. It supplies the stronger 168/25 slope at intercept 43/25.

## Version 1.3.0

The [affine proof](interval/Affine.lean) establishes the upper line for all nonnegative integer lengths relative to every positive base. AffineCut.block gives 81/50 plus 1783/150 times the logarithmic density drop. AffineCut.refined subtracts an additional 2^(3-H)/30 when H ≥ 3 and the drop is at most 1/32. The zero-drop lower example still applies.
