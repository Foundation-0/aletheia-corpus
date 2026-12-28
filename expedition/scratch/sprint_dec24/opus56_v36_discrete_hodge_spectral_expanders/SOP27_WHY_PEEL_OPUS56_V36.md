# SOP-27 Recursive Why-Peel - Discrete Hodge / Spectral-Expander Study

Blinded audit artifact. Pure-math Lean 4.37.1 (`Init`-only) study; content carries no
model/vendor/CLI/agent names. Date: 2026-12-28.

## 1. Stage A -> B: strip labels to the bare operators
Every theme reduces to one object: a symmetric positive-semidefinite matrix `M` over `Q`
(graph Laplacian `L = D - A`, or simplicial `L1 = d0 d0^T + d1^T d1`) and its Rayleigh form
`<x, Mx>` on the balanced subspace `{x : sum x = 0}`.

- Hodge-Helmholtz: `C^1 = im d0 (+) ker L1 (+) im d1^T` - an orthogonal split of 1-cochains
  by that same quadratic form.
- Kirchhoff / Dirichlet / Rayleigh: linear equilibrium minimises `<h, Lh>` and is monotone
  in the conductances.
- Braess: the *nonlinear* Wardrop equilibrium on the same graph shape is non-monotone
  (latency 83 -> 92 when a shortcut is added).
- Expander mixing / Hoffman / Cheeger / Ramanujan: all couple the spectrum of `A` (or `L`)
  to cuts `|dS|` and independent sets.
- Consensus step-size: contraction of `x <- x - eta L x` is governed by `eta` vs `2/(l2+lmax)`.

Bare operator: the Rayleigh quotient `R(x) = <x,Mx>/<x,x>`. Every claim is a rational
inequality between such forms, proved by Cauchy-Schwarz / sums-of-squares (`form_sandwich`),
never by diagonalising (no square roots anywhere).

## 2. Recursive peel (L1 -> L5)
- L1 (era default): "spectral = diagonalised eigenvalues with sqrt." Peeled: stay in `Q`,
  bound the forms directly.
- L2 (own assumption): "Ramanujan `l^2 <= 4(d-1)` implies expansion / no bottleneck."
  Peeled: false at finite `n` (see §3).
- L3 (deeper): "`eta <= 1/lmax` is the sharp contraction threshold." Peeled: sharp is
  `eta <= 2/(l2+lmax)`; strict decrease holds up to `2/lmax`.
- L4 (deeper): "linear Rayleigh monotonicity extends to routing." Peeled: Braess - the
  nonlinear equilibrium breaks monotonicity.
- L5 (bedrock): certified wall = the spectral theorem / Rayleigh-Ritz rendered over `Q` as
  form inequalities. Honest unproved boundaries recorded, not hidden: the asymptotic
  Alon-Boppana `2 sqrt(d-1)` (only `l^2 >= 2d-1` is reached) and the hard Cheeger half.

## 3. Sharpest surprise
Two-bridge dumbbell (`n=8`, 3-regular): `l^2 = 5 <= 8 = 4(d-1)`, so it IS Ramanujan. Yet its
minimum cut ratio `|dS|/(3|S|) = 1/6`, versus Petersen `1/3` - 2x worse. Independently
recomputed from scratch (own integer characteristic polynomial + exhaustive cut enum).
Conclusion: Ramanujan `l^2 <= 4(d-1)` bounds the 2nd-largest |adjacency eigenvalue|, not
conductance, so it does NOT forbid finite-`n` bottlenecks; only the gap `l2` and the cut
ratio separate the two graphs (two-bridge `l2 = 3 - sqrt5 ~ 0.764` vs Petersen `l2 = 2`).

## 4. T1-T4 false-bedrock sieve on the surprise
- T1 (prototype/capacity/bug split): not a defect. Confirmed by zero-shared-code Python
  (integer charpoly, exhaustive cuts) and by the Lean kernel. Intrinsic, not a prototype limit.
- T2 (basis/metric/representation swap): the obstruction is invariant under
  adjacency <-> Laplacian <-> cut-enumeration; `l^2 = 5` and cut `1/6` are both
  representation-independent.
- T3 (dual/quotient/inversion flip): inverting "Ramanujan => expander" classifies a phase
  boundary - at finite `n` the spectral bound is necessary but not sufficient; the dual
  (Laplacian) view exposes the small gap `l2 = 3 - sqrt5` that the `l^2` test misses.
- T4 (true bedrock certificate): the tight bridge between `l2` and conductance is the Cheeger
  inequality; only the easy half (`h >= l2/(2d)`) is proved here, the hard sweep-cut half is
  not. The wall is therefore real and certified by the easy half plus the explicit
  counterexample - not tagged FALSE_BEDROCK_SUSPECT. Hypotheses (d-regular, finite n) cover
  the actual claim.

## 5. Two next-wave formalization unlocks
- U1: Hard Cheeger inequality `l2 <= 2 d phi` (phi = conductance) plus an exact discrete
  Moser / sweep-cut certificate in Lean - turns the one-sided bridge two-sided so a Ramanujan
  bound can actually forbid bottlenecks.
- U2: Higher-dimensional expanders / Garland's method on simplicial complexes - lift the
  1-cochain Hodge split to a cochain-level mixing (high-dimensional Cheeger) lemma,
  generalising the graph results to complexes.

## 6. Stop gate
Bedrock reached at L5 (Rayleigh-Ritz over `Q`). `countBuildable = 2` (U1, U2); the four
canonical physical walls (Kolmogorov/Rice, Shannon, Landauer, Godel/Lawvere) are not engaged
by pure mathematics, so the honest mathematical boundaries (asymptotic Alon-Boppana, hard
Cheeger) are logged as open unlocks rather than false bedrock. Peeling halts here.
