# Karp / Bellman–Ford Duality — Pure-Init Lean 4 (v4.36.0)

**Result:** `KarpBellmanFordDual.lean` builds, passes the fresh kernel re-check, and all 14 audited theorems print `does not depend on any axioms` (no `propext`, no `Quot.sound`, no `Classical.choice`).

## Encoding
- Integer-only: `λ = lamNum/lamDen`, potentials pre-scaled `U = lamDen·u`; edge inequality `u_i − u_j ≤ w_ij − λ` is stored additively as `U i + lamNum ≤ U j + lamDen·w i j`.
- `Nat` weights/potentials, without loss of generality: potentials are defined only up to an additive constant, and `walkWeight_shift` proves that a constant weight shift `c` moves every cycle mean by exactly `c`.
- Core `Int` lemmas (and `Nat.mul_assoc`, `Nat.add_left_cancel`, `Nat.min_self`) depend on `propext`, so three small axiom-free replacements are proved locally.

## Theorems (general graphs, any edge list)
- `weak_duality_cycle`: a feasible potential gives `L·lamNum ≤ lamDen·w(C)` for every closed walk (telescoping by induction).
- `strong_duality_from_zero_slack_cycle`: a zero-slack closed walk `C*` gives `L*·lamNum = lamDen·w(C*)` and `w(C*)·L ≤ w(C)·L*` for every closed walk `C`, so `C*` has the exact minimum mean.
- `tropical_eigenvector_implies_potential`: a right min-plus eigenvector is a Bellman–Ford certificate.

## Concrete 4-node ring + chords (`λ = 3/2`)
- (a) `2u = (2,0,1,0)` is feasible on all 8 edges. (b) `0→2→0` has length 2, weight 3, and zero slack on both edges. Strong duality then gives min mean = 3/2.
- (c) All 7 elementary cycles satisfy `2·weight ≥ 3·length`. Their (length, weight) pairs are (2,3), (3,5), (3,7), (4,10), (3,8), (3,10), (2,7).
- (d) `2v + 2 = (2,0,1,3)` satisfies the min-plus eigen-equation at all 4 nodes, with tight edges 0→2, 1→2, 2→0, 3→0.

## Sign convention note
The source potential `u = (−1, 0, −1/2, 0)` satisfies `u_j − u_i ≤ w_ij − λ`. In the `u_i − u_j` orientation used here, the certificate is its negation `(1, 0, 1/2, 0)`. In that orientation the eigenvector `v` is a potential directly; the familiar `u = −v` holds in the opposite orientation.

## Separation witness (min-plus vs signed phases)
- Signed: the 4-ring splay phasors `1, i, −1, −i` are all unit length and sum to exactly `0`, and `1 + (−1) = 0` — total cancellation.
- Min-plus: `min` is idempotent (`tadd_idem`) and zero-sum-free (`tadd_eq_top`): no finite value has an inverse. Aggregating four equal cycle values returns that value, never `∞`.
- So cycle-mean duality is exact for monotone transport and scheduling. For signed phase dynamics it only bounds magnitudes.
