# Real-only invariants for `GtzWeighted 6 3`

All exact numbers below are produced by `algebra/verify_gtz63_invariants.py`
(`uv run --with numpy --with sympy python3 -I -B algebra/verify_gtz63_invariants.py`).
The complex test point is `trineDesign`, whose chart objective is
`(2 - √5)/6`, not the README decimal `-0.0137`.

Notation: `u_c = g_c / ‖g_c‖`, share `s_c = t_c ‖g_c‖²`, and

```
M_ij = |⟨u_i, u_j⟩|².
```

On the trine, `s_c = 1/2` and

```
M = | 1    1/3  1/3  1/9  1/9  1/9 |
    | 1/3  1    1/3  1/9  1/9  1/9 |
    | 1/3  1/3  1    1/9  1/9  1/9 |
    | 1/9  1/9  1/9  1    1/3  1/3 |
    | 1/9  1/9  1/9  1/3  1    1/3 |
    | 1/9  1/9  1/9  1/3  1/3  1   |.
```

## A. Veronese–Schur slack (fails on the trine)

`Sym_3(ℝ)` has dimension `6`. `Herm_3(ℂ)`, as a real vector space, has
dimension `9`. Frobenius product `⟨A, B⟩ = Re tr(A^* B)`. For unit vectors,
`⟨u u^*, v v^*⟩ = |⟨u, v⟩|²`.

**Identity over ℝ.** Let six unit vectors in `ℝ^3` have shares `s` with
`∑ s_c u_c u_cᵀ = I_3`, and suppose the six rank-1 matrices are linearly
independent. They are then a basis of `Sym_3(ℝ)`. For every unit `v ∈ ℝ^3`
the rank-1 matrix `v vᵀ` lies in that span, so the `7×7` Gram determinant
vanishes. Equivalently, writing `m_i = ⟨u_i, v⟩²` and using that `M` is
invertible,

```
ρ(v) := 1 - mᵀ M^{-1} m = 0.
```

Proof: independence says `det M ≠ 0` (the kernel form of this is
`det_hadamardSquareGram_ne_zero`). The coordinate vector `c` of `v vᵀ` in
the basis satisfies `M c = m`, because

```
(M c)_j = ⟨u_j u_jᵀ, v vᵀ⟩ = ⟨u_j, v⟩².
```

Then `⟨v vᵀ, v vᵀ⟩ = cᵀ M c = mᵀ M^{-1} m`. The left side equals `1`.

**Failure over ℂ, exact.** The trine matrices are independent:

```
det M = 128/243 ≠ 0,     and     M s = 1
```

(the share reconstruction `M s = 1` is field-blind: it is
`⟨u_j u_j^*, I⟩ = 1`). They do not span `Herm_3`. For the probe
`v = (1, 1, 0)/√2`, every entry `m_i` equals `1/3`, and

```
ρ(v) = 2/3,     det G_7(M_1,…,M_6, v v^*) = det(M) · ρ(v) = 256/729.
```

`256/729 = 0.35116598…`, the floating value `0.351166` measured on this
same probe. The icosahedral real design (`icosaAtom`, leverage `3`,
uniform weight `1/6`) has `M = (4/5) I + (1/5) J`, `det M = 2048/3125`,
and `det G_7 = 0` for the same probe.

**What this does not do.** Every real stress-free design satisfies `ρ ≡ 0`,
including a hypothetical real crux. The identity kills complex points. It
does not force `λ_min(S_C) ≥ 1`.

## B. Triple-product gap on the binding triple (fails on the trine)

For a triple with leverages `ℓ_a` and pairings `β_ab = ⟨g_a, g_b⟩`,

```
det(Gram - I) = (ℓ_a-1)(ℓ_b-1)(ℓ_c-1)
              - (ℓ_a-1)|β_bc|² - (ℓ_b-1)|β_ac|² - (ℓ_c-1)|β_ab|²
              + 2 Re(β_ab β_bc β_ca).
```

The three principal `2×2` minors of `Gram - I` are phase-free. Their sum is
`discriminantMinorSum`. The determinant is `discriminantTie`. Over `ℝ` the
Bargmann product `T = β_ab β_bc β_ca` is real, so

```
T = ± √(|β_ab|² |β_bc|² |β_ca|²),     phase defect |T|² - (Re T)² = 0.
```

Over `ℂ` only `|Re T| ≤ |T|`.

**Mixed trine triple `(0, 1, 3)`, exact.** Leverages `3, 3, 3`. Moduli
`|β_01|² = 3`, `|β_13|² = |β_30|² = 1`. Then

```
discriminantMinorSum = 7 > 0,
Re T = 0,
|T|² = 3,
discriminantTie = -2,
phase defect = 3.
```

The two real pins differ from the complex value by the tie-leg gap

```
2(|T| - |Re T|) = 2√3.
```

The positive pin gives

```
-2 + 2√3 > 0.
```

Trace of `S - I` is `6 > 0` and the minor sum is `7 > 0`, both phase-free.
So each mixed triple fails domination **only** in the tie leg, and only
because `Re T` sits at `0` instead of at `+√3`. The kernel statement of
the same gap is `trineTriple_phaseDefect` together with
`trineTriple_realAvatar_det_pos` (`realness_separation_mechanism`).

The positive pin is not a gauge transform of the trine. `T` is
gauge-invariant. Realising `Re T = √3` requires a different configuration
with the same moduli.

**Sign-lift obstruction, independent recount.** The modulus matrix of the
un-normalised atoms is `K_ij = |⟨g_i, g_j⟩|²`, with diagonal `9`,
within-trine `3`, across `1`. Real Gram lifts have diagonal `3` and
off-diagonal `±√K_ij`. After fixing the five signs incident to atom `0`,
`1024` sign patterns remain. Exactly `7` of them are positive semidefinite
in dimension `≤ 6`. None has rank `≤ 3`. Among the `7` PSD lifts the
smallest third eigenvalue is `≈ 1.267949`, and the smallest (over those
lifts) of the largest absolute `4×4` minor is `≈ 29.569219`. This matches
the `7/1024` and `0/1024` census, and it is why the positive pin, which
would dominate a single triple, does not produce a real design.

## C. Grassmann–Plücker Heron defect (fails on a generic 5-tuple)

Five vectors in a 3-dimensional space obey

```
[s a b][s c d] - [s a c][s b d] + [s a d][s b c] = 0
```

over `ℝ` and over `ℂ` (`threeTermBracketRelation` is the real case). If the
three products `x, y, z` are real and `x - y + z = 0`, their squared
lengths `P_1, P_2, P_3` satisfy the degenerate-Heron equality

```
(P_1 + P_2 + P_3)² = 4(P_1 P_2 + P_2 P_3 + P_3 P_1).
```

Over `ℂ` the same alternating sum vanishes, but the products are complex,
and the defect

```
4(|x|²|y|² + |y|²|z|² + |z|²|x|²) - (|x|² + |y|² + |z|²)²
```

is nonnegative and zero precisely on the arg-aligned locus.

On the trine the 5-tuple `(3, 0, 1, 2, 4)` has the Grassmann–Plücker
relation equal to `0`, squared lengths `144, 144, 144`, and defect

```
62208 = 2^8 · 3^5.
```

Twelve of the ordered 5-tuples are nondegenerate in this sense. The
5-tuple `(0, 1, 2, 3, 4)` is degenerate for a trivial reason: `[0, 1, 2] = 0`
because the left trine lies in a complex coordinate 2-plane, and the defect
collapses to `0`. The icosahedral 5-tuple `(0, 1, 2, 3, 4)` has defect `0`.

Same limitation as the Schur slack: the identity holds for every real
design, so it does not by itself push the chart objective out of
`[-4/27, 0)`.

## D. Inequalities that survive the complex witness (discarded)

These were checked before being treated as separators. Each one holds on
the trine, so it cannot be the realness consumer for this witness.

**Fourth-moment floor.** The proved real bound is

```
∑_{c,d} s_c s_d ⟨u_c, u_d⟩⁴ ≥ 3k/(k+2) = 9/5
```

(`nine_fifths_le_shareWeightedFourthMoment`). The trine evaluates to

```
17/9 = 9/5 + 4/45.
```

The floor holds, with slack `4/45`. The icosahedron attains `9/5`, so the
constant is sharp and cannot be raised to exclude the trine. The Hermitian
floor `3/2` also holds. **Discarded as a witness separator.**

**Share reconstruction `M s = 1`.** Holds on the trine and on the
icosahedron. Field-blind. **Discarded.**

**Hermitian characteristic polynomials are real-rooted**, and the
Sharaf al-Din / Tusi discriminant test on `charpoly(S_C)` is therefore
satisfied on both fields. On a mixed trine triple the polynomial is
`(3 - s)((3 - s)² - 5)`, with three real roots. **Discarded.** The Seki
resultant of a field-blind eliminant is in the same class.

**Worst-sign lower bound** `det ≥ budget - 2|T|`. True over `ℂ` as well,
since `Re T ≥ -|T|`. The trine sits strictly above that lower bound.
**Discarded.**

## E. Real window chart at the same algebraic value

`windowChartProjection` is a real projection of trace `3`, stationary at
`(2 - √5)/6` on the four triples `{{0,3,5},{0,4,5},{1,2,3},{1,2,4}}`.
The chart objective is the maximum over all twenty triples, not the
stationary value of the active family. A sweep gives

```
max_C λ_min(W[C]) ≈ +0.091641 > 0,
```

and the idempotence residual is `≈ 10^{-16}`. This agrees with
`not_windowChartProjection_isChartArgmaxValue`: the datum is real and
inside the numerical window as a stationary value, and it is inadmissible
as an argmax. It is not a real counterexample to `GtzWeighted 6 3`.

## F. What is still open

No identity in this note implies `chartObjective ≥ 0` on every real chart.
The three separators that fail on the trine are

1. `ρ(v) = 0` for every unit `v` (exact failure `ρ = 2/3`, `det G_7 = 256/729`),
2. the tie leg equal to the extreme real pin (exact failure gap `2√3` on every mixed triple, with `discriminantMinorSum = 7` already nonnegative),
3. Heron defect `0` (exact failure `62208` on `(3,0,1,2,4)`).

A closing argument has to turn one of these into a constraint on
`max_C λ_min(W[C])` that is false at `(2 - √5)/6` and true on every real
design, including the icosahedron (chart objective `≈ +0.109727`,
design value `3 - 3/√5`) and the known real ties at chart value `0`.
The phase defect and `det G_7 = 0` do vanish on all four real tie families
and fail on the trine. That is a kill gate. It is not a proof of
`chartObjective ≥ 0`.

## G. Adjugate of the Hadamard square

`M` for the trine unit directions has spectrum `2` (once), `4/3` (once),
`2/3` (four times), and

```
det M = 128/243.
```

The adjugate is the same block shape. Diagonal entries `464/729`,
within-block off-diagonal entries `-112/729`, cross-block entries `-16/729`.
In blocks of size `3`,

```
P = (64/81) I + (-112/729) J,    R = (-16/729) J,    adj(M) = [P R; R P],
```

and `M adj(M) = (128/243) I`. The icosahedral matrix
`M = (4/5) I + (1/5) J` has

```
det M = 2048/3125,    adj(M) = (256/3125) (10 I - J).
```

Scaling the six leverage-`3` rows and columns of the Frobenius Gram by
`‖g‖⁴ = 9` multiplies a determinant by `9^6`. The unit-direction value and
the raw value are the same gate:

```
9^6 · 256/729 = 186624.
```

## H. Swap contraction, the real step inside the fourth-moment proof

`FourthMomentRealness.lean` isolates one real step,
`sum_veroneseMomentTensor_swap`: for unit directions,

```
σ = ∑_c s_c ( ∑_{i=1}^3 (u_c)_i² )².
```

A real unit vector has `∑_i u_i² = 1`, so `σ = ∑_c s_c = 3` on every real
design, including every tie. The trine evaluates to `4/3`. The padded SIC
evaluates to `5/3`. The modulus form `∑_c s_c |∑_i u_i²|²` is a different
number: `5/3` on the trine and `7/3` on the padded SIC. The fourth-moment
floor itself stays field-blind on this witness (`17/9 = 9/5 + 4/45`).

## I. Polarity signature, discarded

The trine atoms are isotropic for

```
Q = diag(1/2, 1/2, -1),
```

whose inertia is `(2, 1)`. The same atoms are isotropic for `E_{01}+E_{10}`
and for `i(E_{01}-E_{10})`, both of inertia `(1, 1, 1)`. A definite
Hermitian matrix satisfies `u* Q u > 0`, so inertia `(3, 0)` never occurs in
the complement of a rank-1 frame. The split tetrahedron is isotropic for
`diag(1, 1, -2)`, also inertia `(2, 1)`. The signature `(2, 1)` occurs on
the real equality case. It is not a complex-only cut.

## J. Where the positive Bargmann pin sits on the tie

On `splitTetraDesign` the four directions meet at inner product `-1`.
Twelve triples use three distinct directions. Each has triple product
`T = -1` and `det(Gram - I) = 0`, and those are the tying triples. The
other eight triples contain a duplicated direction, so `S_C` has rank at
most `2` and `λ_min(S_C) = 0`. Those eight are exactly the triples with
positive Bargmann product. The pigeonhole `|T_{+}| ≥ 8` meets equality
here, and the positive-pin triples are the ones that do not dominate.
On the trine every one of the twenty triple products has real part `0`.

## K. The slack is quantified over every unit vector

The probe formula and the universal formula are different predicates.
Write

```
ρ(v) = 1 - || proj_{span{u_c u_c*}} (v v*) ||_F^2.
```

When `M` is invertible this is `1 - m^T M^{-1} m`, and
`det G_7(v) = det(M) ρ(v)`. When `M` is singular the projection
residual stays defined and `det G_7` can still vanish, because seven
matrices in a space of dimension at most `6` are dependent.

On the trine, every unit `v` satisfies

```
ρ(v) = (3 |v_2|^2 - 1)^2 / 6 + 2 |v_0|^2 |v_1|^2.
```

The range is `[0, 2/3]`. The probe `(1,1,0)/√2` and the basis vector
`e_3` both give `2/3`, with `det G_7 = 256/729`. The probe
`(1,0,1)/√2` gives `ρ = 1/24` and `det G_7 = 16/729`. The real unit
vector `(√(2/3), 0, 1/√3)` gives `ρ = 0` and `det G_7 = 0`. One probe
does not decide the trine.

On `paddedDesign` the unit atoms are `(1,0,0)`, the three SIC directions
`(1/√3, √(2/3) ζ, 0)` for `ζ ∈ {1, ω, ω²}`, and the parallel spikes
`(0,0,±1)`. Rank of `M` is `5`, and

```
ρ(v) = 2 |v_2|^2 (1 - |v_2|^2).
```

The maximum is `1/2`. The old probe `(1,1,0)/√2` gives `0`. The probes
`(1,0,1)/√2` and `(0,1,1)/√2` give `1/2`. The probe `(1,1,1)/√3` gives
`4/9`. Every one of these has `det G_7 = 0`, because a `5`-dimensional
span plus one matrix still has rank at most `6`.

On `splitTetraDesign` the same residual is positive. `ρ(e_1) = 2/3`,
`ρ((1,1,0)/√2) = 1/6`, and `ρ((1,1,1)/√3) = 0`, while `det G_7 = 0` on
each of them. The identity `∀ v, ρ(v) = 0` holds for a real design
precisely when the six rank-1 matrices span `Sym_3`. It fails on the
equality case. The identity `∀ v, det G_7(v) = 0` holds for every real
design and also for the padded SIC. It fails on the trine for the probes
whose residual leaves the `6`-dimensional trine span.
