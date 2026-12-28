# Findings

All values are exact. Lean theorem names are given in code font. Vectors that sum to zero are called balanced.

## 1. Hodge decomposition

Let `D₀` and `D₁` be rational matrices with `D₁D₀ = 0`. The degree-one Laplacian is `L₁ = D₀D₀ᵀ + D₁ᵀD₁`.

- **Kernel.** `L₁w = 0` holds exactly when `D₀ᵀw = 0` and `D₁w = 0` (`harmonic_iff`).

- **Existence.** Every `w` equals a gradient plus a co-curl plus a harmonic part (`hodge_exists`).

- **Uniqueness and energy.** The three parts are unique and their squared norms add up (`hodge_unique`, `hodge_pythagoras`).

- **Cohomology.** Every curl-free `w` differs from exactly one harmonic cochain by a gradient (`harmonic_representative`).

For an oriented complex `D₁D₀ = 0` is proved from the incidence data (`Complex2.d1_d0`). In degree zero the Hodge Laplacian equals the graph Laplacian of the edges (`Complex2.L0_eq_lap`).

| Complex | Betti numbers | Test cochain | Gradient, curl, harmonic energy |
| --- | --- | --- | --- |
| Filled triangle | 1, 0, 0 | 6 on edge 01 | 24, 12, 0 |
| Hollow square | 1, 1, 0 | 4 on edge 01 | 12, 0, 4 |
| Hollow pentagon | 1, 1, 0 | 5 on edge 01 | 20, 0, 5 |
| Tetrahedron boundary | 1, 0, 1 | 4 on edge 01 | 8, 8, 0 |
| One face removed | 1, 0, 0 | 12 on edge 23 | 72, 72, 0 |
| Two faces removed | 1, 1, 0 | 8 on edge 02 | 32, 24, 8 |

Dimension is unique for each solution space (`hasDim_unique`), so these numbers admit no alternative.

## 2. Equilibrium and conservation

A network is a symmetric matrix of nonnegative conductances.

- **Conservation.** The Laplacian of any potential sums to zero (`conservation`).

- **Mean value.** Zero net flux at `v` means that `h(v)` is the weighted average of its neighbours (`balance_iff_average`).

- **Dirichlet principle.** Balance outside the boundary is equivalent to minimal energy for the given boundary values (`dirichlet_principle`).

- **Existence and uniqueness.** An equilibrium exists for every boundary condition. It is unique when every vertex is joined to the boundary (`equilibrium_exists`, `equilibrium_unique_of_reach`).

- **Rayleigh monotonicity.** Raising conductances cannot lower the equilibrium energy (`rayleigh_monotone`).

**Bridge circuit.** With arms `1, 2, 2, 1` and bridge conductance `c`, the effective conductance is `(4+3c)/(3+2c)`. It rises strictly from `4/3` and stays below `3/2`. When all arms are equal the bridge carries no current and the value is `1` for every `c`.

**Contrast with routing.** A congestion game on the same graph shape has latencies `10f`, `f+50` and `f+10` and total demand 6. Adding the shortcut raises the latency at every equilibrium from 83 to 92 (`braess_paradox`). With the constant terms removed, the latency is 33 with or without the shortcut.

## 3. Contraction of the heat step

Suppose `a‖x‖² ≤ ⟨x,Lx⟩ ≤ b‖x‖²` for balanced `x`, and write `x' = x - ηLx`.

| Range of `η ≥ 0` | Bound on `‖x'‖²/‖x‖²` | Theorem |
| --- | --- | --- |
| `η(a+b) ≤ 2` | `(1-ηa)²` | `step_contract` |
| `η(a+b) ≥ 2` | `(1-ηb)²` | `step_contract_large` |
| `0 < η < 2/b`, `a > 0`, `x ≠ 0` | strictly below 1 | `step_strict` |

If `b` is an eigenvalue above `a` and `η > 0`, the bound `(1-ηa)²` for its eigenvector forces `η(a+b) ≤ 2` (`step_condition_sharp`). At `ηb = 2` that eigenvector keeps its norm (`step_critical`). The Dirichlet energy decays by the factor `1 - ηa(2-ηb)` (`dirichlet_decay`).

## 4. Regular graphs

Let `G` be `d`-regular on `n` vertices, with `s = |S|` and `t = |T|`. `E(S,T)` counts ordered adjacent pairs, so an edge inside `S ∩ T` counts twice.

- **Mixing.** `(E(S,T) - dst/n)² ≤ λ² s t (1-s/n)(1-t/n)` (`expander_mixing`).

- **Hoffman.** If `A ≥ -μ` on balanced vectors with `μ > 0`, an independent set has at most `nμ/(d+μ)` vertices (`hoffman`).

- **Cuts.** `|∂S| ≥ λ₂ s(1-s/n)` on every graph, regular or not (`cut_bound`).

- **Cheeger, easy half.** `|∂S|/(ds) ≥ λ₂/(2d)` when `0 < s ≤ n/2` (`cheeger_easy`).

The Hoffman bound is attained by every complete graph, every balanced complete bipartite graph, the Petersen graph and the cube.

## 5. Lower bounds on the second eigenvalue

These hold for every `d`-regular graph with `n ≥ 1`.

- **Radius one.** `λ²(n-1) ≥ d(n-d)` (`variance_bound`). Complete graphs attain equality.

- **Radius two.** `λ²(n-d) ≥ n(2d-1) - d³` for `d ≥ 1` (`radius_two_bound`).

- **Every radius.** With `W_k` closed walks of length `k` at a vertex, `nW_{2k+2} - d^{2k+2} ≤ λ²(nW_{2k} - d^{2k})` (`moment_inequality`).

- **Far vertices.** If no walk of length 2 or 4 joins `u` to `v` and `d ≥ 1`, then `λ² ≥ 2d-1`, with no loss in `n` (`far_pair_two`). Distance at least 5 is enough.

On the Petersen graph the first two bounds give `7/3` and `23/7`, and the true value is `4`.

## 6. Explicit graphs

| Graph | Eigenvalues of `A` with multiplicity | `λ²` | Gap | Independence number | Smallest `\|∂S\|/(3\|S\|)` |
| --- | --- | --- | --- | --- | --- |
| Petersen | 3 (1), 1 (5), -2 (4) | 4 | 2 | 4 | 1/3 |
| Cube | 3 (1), 1 (3), -1 (3), -3 (1) | 9 | 2 | 4 | 1/3 |
| Two cliques, two bridges | 3, 1, -1 (4), `±√5` | 5 | `3-√5` | 3 | 1/6 |

- The Petersen graph has girth 5 (`petersen_girth`).

- For the last row, Lean proves `λ²`, the gap and one cut of ratio `1/6`. The spectrum, the independence number and minimality of that cut come from the Python check.

- The gap `3-√5` is stated without square roots: a rational `a` is a valid gap exactly when `a ≤ 3` and `(3-a)² ≥ 5` (`twoBridge_gap_iff`).

- Two full 4-cliques joined by one bridge have a gap between `7/20` and `11/31`. The cut alone gives the weaker bound `1/2`.

## 7. Averaging time

Let `t` rounds with step `η` shrink the squared disagreement of every start by the factor `ε`.

- **Exact worst case.** If `a` is attained and `η(a+b) ≤ 2`, this happens exactly when `(1-ηa)²ᵗ ≤ ε` (`reached_iff`).

- **One test vector.** A balanced `x` with `⟨x,Lx⟩ = ρ‖x‖²` forces `1-ε ≤ 2tηρ` (`rounds_lower`).

- **Condition ratio.** If `0 < a ≤ b` and both values are attained, then `t ≥ (1-ε)(κ+1)/4` for every step size, where `κ = b/a` (`condition_rounds`). The step `2/(a+b)` attains the rate `((κ-1)/(κ+1))²` per round.

- **Cuts.** `(1-ε)s(1-s/n) ≤ 2tη|∂S|` for every cut (`cut_rounds`).

- **Logarithmic upper bound.** With `λ₂ > 0`, step `1/(2d)` and an integer `k ≥ 2d/λ₂`, the factor `1/n²` is reached within `k(log₂ n + 1)` rounds, where `log₂` is rounded down (`regular_log_latency`).

- **Quadratic lower bound.** On the path with `n ≥ 2` vertices, `(1-ε)n(n+1) ≤ 24tη` (`path_rounds`). For `η ≤ 1/2` this gives `t ≥ (1-ε)n(n+1)/12`.

**Direct comparison.** For `ε = 1/100` the Petersen graph needs three rounds at step `2/7`, where each round multiplies the worst case by `9/49`. The two-bridge graph does not reach `1/100` in five rounds for any step size (`expander_beats_bottleneck`).

## 8. Assumptions that needed correction

- **One missing face creates no hole.** The tetrahedron boundary without one face is a disk with `β₁ = 0`. Removing a face kills `β₂`. A harmonic flow appears after a second face is removed.

- **Step size.** The condition `η ≤ 1/λ_max` is sufficient but not sharp. The sharp condition for the rate `(1-ηλ₂)²` is `η ≤ 2/(λ₂+λ_max)`, and strict decrease holds up to `2/λ_max`.

- **One bridge is not regular.** Its end vertices have degree 4 and the others degree 3. The formula `|∂S|/(d|S|)` therefore applies to the two-bridge graph.

- **The cube is not Ramanujan in the strict sense.** It is bipartite, so `-3` is an eigenvalue and `λ² = 9 > 8`. After the parity vector is also excluded, `λ² = 1` (`cube_bipartite_isometry`).

- **The bottleneck graph is Ramanujan.** Its `λ² = 5` is below `8`. At eight vertices this test does not detect a bottleneck; the gap and the cut ratio do.

- **Complete graphs are allowed in the variance bound.** They give the case of equality.

- **Sign of `λ²`.** The weaker mixing bound `λ²st` needs `λ² ≥ 0` as a hypothesis. On one vertex the spectral condition is empty and would admit negative values.

## 9. Scope and limits

Novelty is graded N0 for known results and N1 for new exact instances.

- **N0:** every general theorem in sections 1 to 5 and 7. They are classical or short consequences of classical arguments.

- **N1:** at most the specific certificates and the constants for the bottleneck graphs. No literature search was made for them, so no priority is claimed.

The following points are not proved here.

- The asymptotic Alon-Boppana bound `2√(d-1)` is not proved. The explicit bounds reach `λ² ≥ 2d-1`, which is below `4(d-1)` for `d ≥ 2`.

- No infinite family of expanders with bounded degree is constructed. The logarithmic bound assumes a gap, and it gives `O(log n)` only along a family with uniform `d` and `λ₂`.

- A small cut gives a lower bound proportional to `1/|∂S|`. The quadratic bound is proved for paths, not for every graph with a small cut.

- The hard half of the Cheeger inequality is not treated.

- Betti numbers are defined as dimensions of harmonic spaces over the rationals. Torsion is outside the study, and the Euler characteristic formula is checked only in Python.

- Eigenvalue statements concern rational eigenvalues. The multiplicities add up to `n` for the Petersen graph and the cube, so nothing is missed there.

- The mixing bound is proved for all graphs. The exhaustive check over all pairs of sets covers three graphs.

**Trust.** The 375 public theorems use only `propext`, `Classical.choice` and `Quot.sound`. None is free of axioms. Six of them use `propext` alone, and one uses `propext` and `Classical.choice`. The others also need `Quot.sound`, through function extensionality and library lemmas. Finite tables use `decide +kernel`, which is evaluated by the Lean kernel and adds no axiom.
