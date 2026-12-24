# P671 x TropicalValuationCone — Exact-Z/Q Probe Findings

All arithmetic exact (`fractions.Fraction`, integer exponents); zero floats; zero bare asserts.
100 checks passed; deterministic sorted JSON cert.

## Verified theorems
1. **Thm 1 (TN kills cross-minor cancellation):** for a TN(K) LDU lift (n=3), every dominant
   principal minor has `Delta_I(c) >= 0`, so `D_k(c)=0` iff all `Delta_I(c)=0`. Signed non-TN
   lift with Monge tropicalization `[[0,0,5],[0,0,5],[5,5,10]]`: dominant 2-minors {0,2},{1,2}
   have `Delta = +1` and `-1`, so `D_2(c)=0` with nonzero Deltas — impossible for TN(K).
2. **Thm 2 (LGV bottleneck gap):** n=2 LDU with `a+b+c > d'`: `perm_trop = 2a+b+c = 5`,
   `val(det) = a+d' = 4`, gap `delta = 1 > 0` (shared bottleneck path vs vertex-disjoint).
   Same verified for n=3, n=4 (TN, det>0, `perm_trop >= val(det)`). n=2 intra-minor
   cancellation: `a+d = b+c = 2` with `c11*c22 = c12*c21` drops `val(det)` by `delta=1`.
3. **Thm 3 (strict Monge):** for n=2..5 with `A_ij=(i+1)(j+1)`, the identity permutation
   strictly dominates in every principal minor; `Delta_I(c) = prod c_ii > 0` always.

## n=3 Monge boundary (16 patterns)
Exhaustive enumeration over entries in {0,1,2}: all 16 tight/strict patterns of the four corner
2x2 Monge inequalities are realized by Monge matrices; per-pattern principal-minor dominance
recorded in `P671_TROPICAL_TN_CERT.json` (`thm3_n3_16_patterns`). Cancellation (TIE) of a
principal 2-minor occurs exactly when its corner Monge inequality is tight.

## Receipt
SHA-256 of `P671_TROPICAL_TN_CERT.json` (bit-identical under `python3 -I -B`, `-I -O -B`, `-I -B -W error`):
`fe2fd16b952a021155b0c73df34dca0a06060e7703fb471c3d8f9fc7a4668c2f`

## Lean 4.36.0 formalization scope (Pure-Init)
Puiseux poly as `Int -> Fraction` finsupp; TN via minor sign; tropicalization map; Thm 1 as
`D_k(c) = 0 <-> forall I in I_k, Delta_I(c) = 0` under TN hypothesis; LGV gap as integer inequality.
