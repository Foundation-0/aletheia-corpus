# Reduced semialgebraic system for `GtzWeighted 6 3`

The open sentence is emptiness of `SixThreeCrux`. That sentence is equivalent to `GtzWeighted 6 3` and to `ChartValueTwoRegime (4/27)`.

`ChartValueTwoRegime ε` says that every admissible stationary chart whose value is at least `-ε` already has value at least `0`. At `ε = 4/27` this restates the cell (`chartValueTwoRegime_four_div_twentySeven_iff_gtzWeighted_six_three` in `Gtz/Reduction/ResidualThreading.lean`, and `isEmpty_sixThreeCrux_of_chartValueTwoRegime` in `Gtz/Quantitative/ChartValueTwoRegime.lean`).

`ChartValueBandExclusion ε` is the weaker sentence that every crux has chart value `≤ -ε`. The proved floor is chart value `≥ -4/27` (`SixThreeCrux.neg_four_div_twentySeven_le_chartObjective`). For `ε > 4/27` the band contradicts the floor and empties the crux. At `ε = 4/27` the band pins any crux to the single value `-4/27` and does not empty the cell. A proof of the band on `(0, 4/27]` is still open, and it still needs a covering ingredient at the same width.

## Dictionary

A real weighted design is vectors `g_1, …, g_6 ∈ ℝ^3` and weights `t_c > 0` with `∑ t_c = 1` and `∑ t_c g_c g_cᵀ = I_3`.

Domination ignores the weights. A triple `C` dominates when `S_C = ∑_{c∈C} g_c g_cᵀ` satisfies `λ_min(S_C) ≥ 1`. The design value is `Phi = max_{|C|=3} λ_min(S_C)`. The threshold is `1`.

The chart is `P_cd = √(t_c t_d) ⟨g_c, g_d⟩`, so `trace(P) = 3` and the diagonal entries are the shares `s_c = t_c |g_c|²` with `∑ s_c = 3`. The gap is `W = P − diag(t)`. The chart objective is `G = max_{|C|=3} λ_min(W[C])`. The threshold is `0`. Under uniform weights `t_c = 1/6`, `G = (Phi − 1)/6`. For unequal weights the two spectra are congruent by a positive diagonal, so `G < 0` is the same event as `Phi < 1`, but the eigenvalues are not a shift by `1/6`.

For three distinct heavy atoms, domination is the pair of `S_3`-invariant inequalities in `Gtz/Quantitative/DiscriminantSystem.lean` and `dominates_triple_iff_symmetricLegs`:

- `heavyExcess(c) = |g_c|² − 1`
- `atomPairing(c,d) = ⟨g_c, g_d⟩`
- `discriminantMinorSum` is the sum of the three principal `2×2` minors of `Gram(C) − I`
- `discriminantTie = det(Gram(C) − I)`

Both are polynomials in the Gram entries. `discriminantTie` has degree 3 in those entries and degree 6 in the coordinates.

## Free parameters after the reductions already proved

Count, before any inequality:

- 6 atoms in `ℝ^3`: 18 coordinates.
- 6 positive weights with `∑ t_c = 1`: 5 coordinates.
- Parseval is 6 scalar equations, one for each entry of a `3×3` symmetric matrix.
- Left `O(3)` acts on the atoms and does not change `Phi` or `G`. Its dimension is 3.

The resulting dimension is `18 + 5 − 6 − 3 = 14`.

The same 14 arise in the gauge-fixed Stiefel picture the brief asked for. Orthonormal rows `U ∈ ℝ^{3×6}` with `U Uᵀ = I_3` have 12 coordinates, and left `O(3)` removes 3, leaving 9. The shares `s_c > 0` with `∑ s_c = 3` add 5. Total 14. The split `s_c = t_c ℓ_c` with `ℓ_c = |g_c|²` and `∑ t_c = 1` is then one positive scale per atom subject to that sum.

`S_6` only chooses a fundamental domain. It does not cut the dimension.

On the negative set `{G < 0}` the following are already theorems, so they are inequalities or consequences, not extra free coordinates:

- The six matrices `g_c g_cᵀ` are a basis of `Sym_3(ℝ)` (dimension 6), and the Parseval weights are the unique solution of that linear system (`weight_unique_of_chartObjective_neg`).
- The design is all-heavy (`ℓ_c > 1`), stress-free, and has no parallel pair.
- The chart value lies in `[-4/27, 0)`.
- A disjoint two-block argmax family is empty. At least three triples attain the maximum.

The uniform-weight `ℚ(√5)` tie attains `Phi = 1` and has a parallel pair, so it is an equality case and not a crux. The split tetrahedra attain `Phi = 1` with four distinct directions and duplicated atoms. An SOS certificate with a positive margin is incompatible with both families.

The stationarity variety inside this 14-dimensional set is not given a proved dimension here. The repository records a measured Krull dimension in `{3, 4, 5}` for that variety. That measurement is not re-proved in `cert/`.

## The system

Variables, real:

- Gram entries `Γ_cd = ⟨g_c, g_d⟩` for `1 ≤ c ≤ d ≤ 6` (21 numbers), or the 18 atom coordinates.
- Weights `t_1, …, t_6`.

Equalities:

1. `t_c > 0` and `∑_{c=1}^6 t_c − 1 = 0`.
2. `∑_{c=1}^6 t_c g_c g_cᵀ − I_3 = 0` (six polynomials, quadratic in the coordinates and bilinear in `(t, Γ)`).
3. Rank at most 3: every `4×4` minor of `Γ` is `0`. There are `C(6,4)² = 225` of them. They are the real rank equations. They are not implied by the Hadamard square `M_cd = Γ_cd²`.
4. Real triple-product identity, one per triple: `(Γ_ab Γ_bc Γ_ca)² − Γ_ab² Γ_bc² Γ_ca² = 0`. Over `ℝ` this is automatic because the product is real. Over `ℂ` it is the separator `mmm − (Re τ)² = 0`.
5. Real Veronese dependence: for every real rank-1 matrix `v vᵀ`, the `7×7` Gram determinant of `{g_c g_cᵀ}` together with `v vᵀ`, in the Frobenius pairing, is `0`. Any seven vectors in the 6-dimensional space `Sym_3(ℝ)` are dependent, so this identity holds for every real 6-tuple. It is a field separator, not an extra constraint on real designs.

Inequalities for a hypothetical crux:

6. `G ∈ [-4/27, 0)`. Equivalently, every triple fails `S_C ⪰ I`, and the value is at least `-4/27`.
7. For every triple of distinct indices, `discriminantMinorSum < 0` or `discriminantTie < 0`.
8. `ℓ_c > 1`, the `2×2` principal minors of `Γ` are positive (no parallel pair), and the design is not on the equal-share stratum.

Gauge fixing that preserves the equations: `g_1` along `e_1`, `g_2` in `span{e_1, e_2}`. That spends the 3 degrees of `O(3)` and leaves the 14 above. It does not produce a 9-parameter chart. The 9 Stiefel parameters still carry the 5 share parameters.

## Complex points the system must reject

Any identity built only from traces of Hermitian polynomials holds on these points and cannot close the cell.

- `trineDesign`. Atoms `(√2, 0, ω^j)` and `(0, √2, ω^j)`, `ω = −1/2 + i √3/2`, weights `1/6`, leverages `3`. Design value `3 − √5`. Chart value `(2 − √5)/6`, and `(2 − √5)/6 + 4/27 = (26 − 9√5)/54 > 0` because `676 > 405`. The same chart value lies in `(-4/100, -17/500)`. Mixed-triple characteristic polynomial `x³ − 9x² + 22x − 12 = (x − 3)(x² − 6x + 4)`. On a mixed triple, `Re τ = 0` and `mmm − (Re τ)² = 3`.
- Padded SIC, weights `9/40` four times and `1/20` twice. The repository records the scaled pair excess `−37/243` and the leverage `20/9`. A float screen in `cert/exact_attack.py` gives chart value `−0.013675` and design value `0.939222`. The README decimal `−0.0137` matches that chart screen. The trine chart is the sharper formal witness inside the same window. The kill gate uses the trine.

## Real points a certificate for `Phi ≥ 1` must meet with slack `≥ 0`

- Balanced split tetrahedron, weights `(1/4, 1/4, 1/8, 1/8, 1/8, 1/8)`. Parseval holds over `ℚ`. Twelve dominating triples, each with gap determinant `0`, so `Phi = 1`.
- Uniform-weight `ℚ(√5)` tie. Twelve triples at gap determinant `0`, four at `−4`, four at `−10`. The eight negative triples are rank-deficient. `Phi = 1`. This design has a parallel pair.
- Icosahedron, weights `1/6`, squared overlap `9/5`. Ten triples dominate. The positive sign class has `λ_min = (15 − 3√5)/5 > 1`. This is a strict example, not a tie.

## What was tested, and the obstruction that remains

`numpy`, `scipy`, and `cvxpy` are not installed. No floating SDP was solved, and no rational Gram rounding of an SDP was run. A Putinar certificate with a positive margin is incompatible with the ties at `Phi = 1`. A polynomial identity in Hermitian traces lifts to the trine, where `Phi = 3 − √5 < 1`.

Constant weights `1/20` on the twenty triples fail on the balanced split tetrahedron. The exact enclosure of the average of `λ_min` is `(786429/1310720, 196611/327680)`, and the upper end is `< 1`, while `Phi = 1`.

Plücker weights `α_C ∝ det(S_C) = det[g_i, g_j, g_k]²`:

- Balanced split tetrahedron: the weighted average encloses `1` in `(262143/262144, 131073/131072)`.
- Uniform `ℚ(√5)` tie: the weighted slack is exactly `0`, because the failing triples have determinant `0`.
- Icosahedron: the weighted average equals `(33 − 9√5)/10`. The slack against `1` is `(23 − 9√5)/10 > 0` because `529 > 405`.
- Trine, one mixed triple `(L0, L1, R0)`: the characteristic polynomial is `x³ − 9x² + 22x − 12`, so the determinant is `12` and the spectrum is `{3, 3 ± √5}`. The smallest eigenvalue is `3 − √5 < 1`. One planar block has determinant `0`. The kernel states the same mixed spectrum on all eighteen mixed triples. This script certifies one mixed triple and one planar block.

The same weight does not prove `Phi ≥ 1` on a general real design. Sample 389 of the float scan in `cert/plucker_probe.py`, rounded to denominator `64` and corrected by the exact pencil, has weights

`21/32, 3/32, 3/64, 1/64, 3/64, 9/64`

and the six vectors recorded in `cert/plucker_break_certificate.md`. Triple `(0, 2, 5)` has `λ_min ≥ 4/3`. The `det(S_C)`-weighted average of the twenty values has exact upper bound `< 24/25`. The design satisfies `Phi ≥ 4/3` and the weighted average is `< 1`.

Real separators that do fail on the trine, checked with `Fraction` arithmetic in `cert/exact_attack.py`:

- Sign lifts of the trine moduli (diagonal `3`, within-block `±√3`, cross `±1`), gauge-fixed on the edges out of atom 0: `7/1024` are positive semidefinite and `0/1024` have rank `≤ 3`. The softest positive-semidefinite lift has a `4×4` minor `−12 + 24√3`, whose absolute value is `24√3 − 12`. Every such lift has some minor square `> 874`, since `938814067941/1073741824 > 874`.
- Frobenius `det G_7` on the leverage-3 atoms with probe `v = (1, 1, 0)/√2` equals `186624` on the trine and `0` on the icosahedron plus `e_1`. The unit-direction Gram used by the invariant note has determinant `256/729`, and `186624 = 9^6 · 256/729`. Both numbers are the same Schur complement, `det(M) · ρ` with `ρ = 2/3`, up to the factor `9` on each of the six atom rows.
- The icosahedron satisfies `τ² = mmm` on every triple. The trine mixed triple has defect `3`.

These separators exclude the trine. They hold on every real design whose atoms lie in `ℝ^3`, including every tie, so they do not force `Phi ≥ 1`.

No branch-and-bound of the 14-parameter set was completed. The remaining obstruction is a real design in this 14-parameter set, stationary, with chart value in `[-4/27, 0)`, or a real-only Positivstellensatz certificate that vanishes on the tie locus and is incompatible with `G < 0`. The Plücker combination is not that certificate.

Verdict from this file: `OPEN_DIAGNOSIS`. The cell is not proved and no real counterexample was certified.

## Sign pin, after the integer frame

`cert/bargmann_pin_obstruction.py` checks three real designs and one sign census.

The integer frame with columns `(17,17,12)`, `(17,-17,-12)`, `(-17,-17,12)`, `(-17,17,-12)`, `(0,0,16)`, `(0,0,18)`, weights `1/6`, and scale `√6/34` satisfies `∑ col colᵀ = 1156 I`. Four triples dominate (`λ_min ≥ 2153/2000`). The `det(S)`-weighted average of `λ_min − 1` is at most `-645252885/38788923392 < -1/61`. All four dominating triples have negative Bargmann product. The twelve positive products fail to dominate.

On the balanced split tetrahedron the twelve tying triples have product `-1` and `det(Gram−I) = 0`. The eight positive products have `λ_min = 0`. The negative-pin Gram `[[3,-1,-1],[-1,3,-1],[-1,-1,3]]` has `det(Gram−I) = 0`. The positive-pin Gram with off-diagonal entries `+1` has determinant `4`.

On the icosahedron the ten positive-Bargmann triples dominate and the ten negative ones do not.

`σ − 3 = 0` on every real design with shares summing to `3`. On the trine, `σ = 4/3`, so the gap is `-5/3`. The quantity vanishes on the tetra tie and on any real crux.

Of the 1024 gauge-fixed sign patterns on `K_6`, 948 have no 5-subset switching to all-negative edges, and each of those 948 has at least 8 positive triples. The histogram is `8:240, 10:392, 12:240, 14:60, 16:15, 20:1`. This separates the trine, whose twenty triple products have real part 0. It does not select the sign of the maximizing triple.
