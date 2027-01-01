# Solution 08 — Formal foundations in Lean 4

**Ali Sheikh — co-authored Humanity**

## The solution

Machine-proved finite lemmas under Solutions 01–04: 2ⁿ subsets and S≤2ⁿ; a planted key is always counted, S≥1; exact centre μ=Σxᵢ/2; exact conditional variance σ²=Σxᵢ²/4 for fixed weights; the gcd factor divides weights and any reachable target; distinct sums ≤2ⁿ; deficiency ratios in [0,1] with specification and achievement independent; G=(μ,γ,A,δmax,π) as data with acceptance δ≤δmax.

## The bridge

The finite skeleton of the door is proved: centre, conditional variance and the gcd obstruction are exact identities, and the deficiency pair and G=(μ,γ,A,δmax,π) stand as formal data with acceptance δ≤δmax. This is the formal ground the measured solutions stand on.

## Check it

Lean 4.14 with Mathlib; `lake build` succeeds with no `sorry`, standard axioms only. Source in [`verification/`](verification/): [verification/LeanProof/Basic.lean](verification/LeanProof/Basic.lean).

Every number reruns from `verification/`; see `VERIFICATION.md` at the root.
Reservations stand last, in `RESERVATIONS-EN.md` at the root.
