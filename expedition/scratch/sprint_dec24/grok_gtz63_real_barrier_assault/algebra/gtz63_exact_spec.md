# Exact specification of `GtzWeighted 6 3`

Ground truth is the Lean development in `gtz_repo/`. The nearby negative
decimals are different objects.

- `trineDesign` has chart objective `(2 - √5)/6 = 1/3 - √5/6 ≈ -0.039344662917`,
  inside `[-4/27, 0)`.
- `paddedDesign` has chart objective `11/40 - √3/6 ≈ -0.013675134595`. This is
  the README decimal on line 247. Design value `20/9 - 20√3/27`. Weights
  `9/40` four times and `1/20` twice. The weights are not uniform, so the
  chart is not `(Φ - 1)/6`.
- `UniformShareTwoPairSumLaw` (`Gtz/Reduction/UniformShareOneCross.lean:841`)
  is a different open predicate. Its KKT mean fails by `0.0137`.
- `icoValue = (17 - 3√41)/60` is the icosahedral fake-crux level, a third
  negative algebraic number.

Checked by `algebra/verify_gtz63_invariants.py`.

## 1. The design statement

From `Gtz/Core/Basic.lean`.

A weighted design of size `(m, k)` is vectors `g_c ∈ ℝ^k` and weights `t_c`
with

- `t_c > 0`,
- `∑_c t_c = 1`,
- `∑_c t_c g_c g_cᵀ = I_k`.

The subset sum is **unweighted**:

```
S_C = ∑_{c ∈ C} g_c g_cᵀ.
```

`C` dominates when `S_C - I` is positive semidefinite, i.e. `λ_min(S_C) ≥ 1`.

```
GtzWeighted 6 3 : ∀ D : WeightedDesign 6 3,
  ∃ C ⊂ {0,…,5},  |C| = 3,  S_C ⪰ I_3.
```

There is no factor `1/6` in `S_C`. The weight `1/6` appears only when a design
is uniform. Domination does not mention the weights
(`subsetSum` is weight-free). The normalization `∑ t_c g_c g_cᵀ = I` is the
Parseval identity, not `∑ g_c g_cᵀ = I`.

Share and direction, from `Gtz/Quantitative/FourthMomentRealness.lean`:

```
s_c = t_c ‖g_c‖²,     u_c = g_c / ‖g_c‖,     ∑_c s_c u_c u_cᵀ = I_3,     ∑_c s_c = 3.
```

## 2. The chart statement, and the open window

From `Gtz/Reduction/CompactnessReduction.lean` and
`Gtz/Reduction/ChartAttainment.lean`.

A chart point is a real symmetric idempotent `P` on `ℝ^6` with `tr P = 3`,
and weights `t_c ≥ 0` summing to `1` (zeros allowed; this is the
compactification). The gap is

```
W = P - diag(t),     P_{ab} = √(t_a t_b) ⟨g_a, g_b⟩
```

when `P` comes from a design (`projectionOfDesign`). The chart objective is

```
chartObjective(P, t) = max_{|C|=3} λ_min(W[C]).
```

The threshold is **zero, not one**:

```
chartObjective ≥ 0  ⟺  some 3-subset chart-dominates.
```

`dominates_iff_chartDominates` identifies design domination with chart
domination. They share the threshold. They do not share the numerical value
when the weights are non-uniform, because the two matrices are congruent by
`diag(√t_C)` rather than equal.

On a **uniform** design `t_c = 1/6`,

```
λ_min(W[C]) = (λ_min(S_C) - 1) / 6.
```

A `(6, 3)` crux (`Gtz/Quantitative/SixThreeCrux.lean`) is a weighted design
that globally minimises `chartObjective` on the closed chart domain, at a
strictly negative value, with no dominating triple, every leverage `> 1`,
every co-singleton strictly dominating, no parallel pair, and not the
equal-share stratum. Nonemptiness of `SixThreeCrux` is equivalent to the
failure of `GtzWeighted 6 3`.

The proved window (`SixThreeCrux.neg_four_div_twentySeven_le_chartObjective`)
is

```
-4/27 ≤ chartObjective(crux) < 0.
```

`-4/27 = -0.148148…`. The older stationarity floor `-1/6` is strictly weaker
(`neg_inv_six_lt_neg_four_div_twentySeven`).

`ChartValueBandExclusion(band)` (`Gtz/Quantitative/ValueLaneBandExclusion.lean`)
says every crux has `chartObjective ≤ -band`. For `band > 4/27` the floor
already empties the crux. At `band = 4/27` every crux is pinned to the single
value `-4/27`, and the cell is not emptied. The predicate equivalent to the
cell is `ChartValueTwoRegime(4/27)`
(`Gtz/Quantitative/ChartValueTwoRegime.lean:364`): every admissible stationary
chart datum on a real design with value `≥ -4/27` already has value `≥ 0`.

The equality case is `splitTetraDesign`
(`Gtz/Ties/SplitTetrahedronTie.lean`). Directions `(0,1,2,2,3,3)` on
`tetraAtom`, weights `(1/4, 1/4, a, 1/4-a, b, 1/4-b)`. A best triple has
`λ_min(S_C - I) = 0`, so the chart objective is `0`. A positive margin fails
this tie.

## 3. The complex witness, exactly

`Gtz.trineDesign` in `Gtz/Complex/SharpConstantLedger.lean`:

```
ω = -1/2 + i √3 / 2,
g_j     = (√2, 0, ω^j),     j = 0, 1, 2,
g_{3+j} = (0, √2, ω^j),
t_c = 1/6,
‖g_c‖² = 3,
s_c = 1/2.
```

Parseval `∑ t_c g_c g_c^* = I_3` is `trineParseval`. Eighteen mixed triples
(two atoms on one axis, one on the other) have

```
λ_min(S_C) = 3 - √5 = 0.763932022500… < 1.
```

The two coplanar triples have `λ_min(S_C) = 0`. Therefore the chart objective,
which is a **maximum**, equals the mixed value

```
chartObjective = ( (3 - √5) - 1 ) / 6 = (2 - √5)/6 = 1/3 - √5/6.
```

This is the declaration `windowChartValue` in
`Gtz/Quantitative/ClassRouteCost.lean`, and
`windowChartValue_eq` in `Gtz/Complex/TrineStationaryData.lean` proves the
trine's tight blocks attain it. Numerically `-0.039344662917`. It lies
strictly inside `[-4/27, 0)`
(`neg_four_div_twentySeven_lt_windowChartValue`).

The same algebraic number is also the stationary value of a **real** chart
datum (`windowChartProjection`, integer core `B` with `B² = 5 I`,
`P = ½ I + (√5/10) B`). That datum is not a counterexample:
`not_windowChartProjection_isChartArgmaxValue` proves the triple `{1, 3, 4}`
has nonnegative gap form, so the value is not the maximum. A direct
eigenvalue sweep of all 20 blocks gives chart objective `≈ +0.091641 > 0`.

## 4. What a real proof must consume

Every identity that uses only the Hermitian polynomial ring
(traces, `|⟨g_a, g_b⟩|²`, the modulus budget, Cauchy–Binet sums of
`|det|²`, real-rootedness of Hermitian characteristic polynomials) holds
on the trine. The trine is stress-free in `Herm_3`: `det M = 128/243 ≠ 0`
for `M_ij = |⟨u_i, u_j⟩|²`, and `M s = 1` reconstructs the shares on both
fields.

The quantities that fail on the trine are recorded in
`algebra/gtz63_real_invariants.md`.

## 5. File map

| Object | Declaration | File |
| --- | --- | --- |
| `GtzWeighted` | `GtzWeighted` | `Gtz/Core/Basic.lean:66` |
| design domination | `Dominates`, `subsetSum` | `Gtz/Core/Basic.lean:54–62` |
| chart objective | `chartObjective` | `Gtz/Reduction/ChartAttainment.lean:438` |
| gap `W = P - diag t` | `chartPointGap` | `Gtz/Reduction/CompactnessReduction.lean:274` |
| crux | `SixThreeCrux` | `Gtz/Quantitative/SixThreeCrux.lean:221` |
| window floor | `neg_four_div_twentySeven_le_chartObjective` | `Gtz/Quantitative/SixThreeExclusionFrontier.lean:165` |
| band exclusion | `ChartValueBandExclusion` | `Gtz/Quantitative/ValueLaneBandExclusion.lean:244` |
| trine | `trineDesign` | `Gtz/Complex/SharpConstantLedger.lean:203` |
| chart value | `windowChartValue` | `Gtz/Quantitative/ClassRouteCost.lean:741` |
| symmetric legs | `dominates_triple_iff_symmetricLegs` | `Gtz/Quantitative/PositivstellensatzRankThree.lean:337` |
| two-regime predicate | `ChartValueTwoRegime` | `Gtz/Quantitative/ChartValueTwoRegime.lean:364` |
| split tetrahedron | `splitTetraDesign` | `Gtz/Ties/SplitTetrahedronTie.lean:69` |
| padded SIC | `paddedDesign` | `Gtz/Complex/ComplexPadding.lean:314` |
| pair-sum law | `UniformShareTwoPairSumLaw` | `Gtz/Reduction/UniformShareOneCross.lean:843` |
| fake-crux level | `icoValue` | `Gtz/Wave/IcosahedralFakeCrux.lean:21` |
