# Lean formalization

[FarzanAhmedHossain](https://github.com/FarzanAhmedHossain) contributed the Lean proof with Claude Sonnet 5.6 in [PR #2872](https://github.com/1337isnot1337/solved-conjectures/pull/2872). The [submitted revision](https://github.com/1337isnot1337/solved-conjectures/commit/0da278b7a88294f69c19bb9647a4a4bf8c6a6bc6) passed the [Lean audit and kernel replay](https://github.com/1337isnot1337/solved-conjectures/actions/runs/51558060805/job/159346264277).

The modules in [`lean/Conjectures/RandomCayleyIndependence/`](../../lean/Conjectures/RandomCayleyIndependence/) (root file [`RandomCayleyIndependence.lean`](../../lean/Conjectures/RandomCayleyIndependence.lean)) formalize the main theorems of this package. They use only Mathlib, with no `sorry`, no custom axioms and no native computation. Each main theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

**Formalized**

- The forbidden-sums theorem of [FORBIDDEN-SUMS.md](FORBIDDEN-SUMS.md): for every finite abelian group `G` of order `n` and every `1 <= t <= n` there is `T` of size `t` such that `|A| > (n/t) 2^(C E)` implies `T + (A +^ A) = G` (`ForbiddenSums.forbidden_sums_hit`), and every independent set of the sum graph of `T` has size at most `(n/t) 2^(C E)` (`forbidden_sums_independence`). Here `E = L^(2/3) (log_2 (2L))^(1/3)` and `L = log_2 (2n)`. The Lean statements assert that an absolute constant `C > 0` exists; the proof takes `C = 1800000`. With that value the bound is below the trivial bound `n` only if `log_2 (2n)` exceeds `4 * 10^20`, even for `t = n`.
- The rectangle theorem of [PROOF.md](PROOF.md) and its corollaries for random entangled graphs, Cayley and Cayley sum graphs, and empty rectangles.
- The fixed-weights, overlap and polynomial-score estimates of [RESAMPLING.md](RESAMPLING.md). The projection inequality (5) takes the projection identity as a hypothesis.

**Not formalized**

- The application to `f_2(G)`, and the corollary `n - n^(1/2+o(1))` for non-sumsets, which uses the external lower bound of Chae and Lee.
- The undirected Latin-square graph, the retention consequence, the comparison with Wein's normalization and the resulting bound `k <= p^(-1) log^(O(1)) (2n)`, and the sharpness example "Dependence on degree".
- Empty rectangles for colourings of bounded local degree (`empty_rectangle` assumes a proper colouring), and selection rules with auxiliary randomness (`overlap_resample` treats deterministic rules).

## Modules

- `Prob`: independent Bernoulli bits as a finite product measure (`Ex`, `Pr`), Bernstein's inequality in the form needed (`Pr_bernstein`).
- `Spectral`: symmetric eigendecompositions, a two-eigenbasis trace exchange inequality, and a trace inequality `sum_exp_add_le`.
- `Predict`: matrix multiplicative-weights prediction (`exists_prediction`) and a noncommutative Khintchine moment bound for Rademacher sums (`moment_bound`).
- `Thinning`: expected truncated multiplicity under independent thinning of matchings.
- `Rectangle`: `rectangle_estimate`.
- `Independence`: bounded local degree, independence numbers, Cayley and Cayley sum graphs, empty rectangles.
- `Weights`: `weight_sq_le`, the fixed-weights estimate.
- `Selections`: `overlap_resample`, `polynomial_scores`, `polynomial_scores_probability`, `selection_low_degree`.
- `ForbiddenSumsCode`: for `p` prime, a family of `N` vectors in `F_p^d` indexed by a finite type with `|{u : a_u . m = 0}| <= (1/p + eta) N` for every nonzero `m` (`exists_code`), by a counting argument.
- `ForbiddenSumsDesign`: weak designs, `exists_design`: rows `e_i` of size `l` in a set of size `4 l^2 (log_2 r + 1)` with `sum_{j<i} 2^{|e_i meet e_j|} <= r - 1`.
- `ForbiddenSumsDecode`: `list_decode`, the Johnson-type bound `(|M| + 1) h^2 < 2` for a code with pairwise agreement at most `1/p + eta`, `eta <= h^2/2`.
- `ForbiddenSumsHybrid`: `hybrid`, the hybrid argument: if at least half the seeds give images of size at most `p^r/2`, some output coordinate is predicted from the previous ones with advantage `1/(4 r p)` over the trivial rate `1/p`.
- `ForbiddenSumsReconstruct`: seed merging and `reconstruct`, a predictor of advantage `2h` for the design-seeded linear maps forces `|U| h^3 <= 2 p^(r-1)`.
- `ForbiddenSumsExtractor`: `extractor`, the Section 1 statement: at most `2^{seedBits p d}` linear maps `F_p^d -> F_p^r`, each pair of sets of size above `1024 r^3 p^(r+2)` is mapped by one of them onto more than half the codomain (a smaller threshold than the written `(2pd)^40 p^r`; the seed bound `seedBits p d` depends on `log d` where Section 1 of the written proof has `log(2r)`, which is weaker but enough for Section 2).
- `ForbiddenSumsLayer`: `layer_T`, Section 2: hitting sets `T_e` with `|T_e| 2^e <= |Q| 2^kappa` for groups with a nearly additive embedding into `F_p^d`.
- `ForbiddenSumsRadix`: approximate integer embeddings of mixed radix groups (`Emb`, carries) and `layer_of_emb`.
- `ForbiddenSumsChain`: chains of layers (`Good`), the regularization over profiles and `chain_final`, Section 4.
- `ForbiddenSumsStructure`, `Cost`, `Total`, `Num`: Section 3, the decomposition into a top mixed radix block with a Bertrand prime and an elementary kernel chain over `H -> pH`, and the cost accounting `Ctot`.
- `ForbiddenSumsCore`, `Final`: the natural number form with `X <= 300000 Y`, and the theorem with real exponent `C E`.

The forbidden-sums proof follows the written one, with different constants and a different route for distinctness and regularization. No error was found in the written proof. The sum-set form is proved by applying the hitting statement to `-A`.

## Statements

Bits have mean `p` (`Pr p` and `Ex p` are over `γ → Bool` with the product law); `selectedCount col ξ A B` counts edges of `A × B` whose colour is selected, `edgeCount` counts all edges, and `logN α β = log (2 (|α| + |β|))` with the natural logarithm. In the random-colour theorems types live in any universe; the forbidden-sums theorems are stated for `G : Type`.

**Lean excerpt**

```lean
theorem rectangle_estimate (col : α → β → Option γ) (hcol : IsProper col) {p η : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (hN : 2 ≤ Fintype.card α + Fintype.card β) :
    1 - (((Fintype.card α : ℝ) + Fintype.card β) ^ 10)⁻¹
      ≤ Pr p fun ξ : γ → Bool => ∀ (A : Finset α) (B : Finset β),
        |(selectedCount col ξ A B : ℝ) - p * edgeCount col A B|
          ≤ η * p * edgeCount col A B
            + 1000000 * (η ^ (-(5:ℝ) / 3) * ((A.card:ℝ) * B.card) ^ ((2:ℝ) / 3)
                * logN α β ^ ((4:ℝ) / 3)
              + η⁻¹ * ((A.card:ℝ) + B.card) * logN α β)
```

- `rectangle_estimate_degree`: the same for colourings with each colour of degree at most `Δ`, with error term `2Δ · errorTerm` and failure probability `N⁻⁸`.
- `independence_bound`: for a colouring `f : Sym2 V → γ` of the complete graph with local degree at most `Δ`, with probability at least `1 - (2n)⁻⁸` every independent set has size at most `C (Δ/p)^{3/2} log²(2n)` (explicit `C = 2·10^14`).
- `cayley_independence`: for every finite group, selecting inverse pairs with probability `p`, independence number at most `C p^{-3/2} log²(2n)` with probability at least `1 - (2n)⁻⁸`. `sum_graph_independence`: the same for Cayley sum graphs on finite abelian groups.
- `empty_rectangle`: in a properly coloured complete bipartite graph, an unselected rectangle has a side of size at most `C log N / p` or area at most `C log⁴ N / p³`.
- `weight_sq_le`: `E W(G_X, a)² ≤ C B(Δ/q) ‖a‖²` for every fixed `a`, with `B(t) = t log²(2t)` (`rate`), where `C = weightConst`.
- `overlap_resample`: expected overlap of any two selection rules under `θ`-resampling is at most `C B(Δ/(θp))`.
- `polynomial_scores`: `E W(G_X, g(X))² ≤ 3C B(Δ(D+1)/p) E‖g‖²` for polynomial scores of degree at most `D` (written in centred monomials `poly`); `polynomial_scores_probability` is the Markov corollary and `selection_low_degree` is inequality (5) of RESAMPLING.md, taking the projection identity as hypothesis.

## Differences from the written proofs

- The prediction step uses a half-step constant in the multiplicative weights potential, and the noncommutative Khintchine inequality is proved directly from a trace exchange inequality in place of the matrix Bernstein inequality of Tropp (Mathlib has neither Golden–Thompson nor matrix Bernstein). The first estimate in (4) of RESAMPLING.md is therefore obtained from a Khintchine moment bound plus symmetrisation and a degree moment bound, with explicit constants.
- All constants are explicit. They are large: `cayley_independence` improves on the trivial bound only for `n` above about `10^18`, and `weightConst` is about `8 * 10^34`. Polynomial scores are given directly in centred monomials, which avoids the multilinear reduction of the written proof; `selection_low_degree` assumes the orthogonal projection identity instead of defining the projection.

## Credit and duplicate check

The mathematics is from the package in this directory, building on Alon–Pham, the matrix learning methods of Aaronson et al., Conlon–Fox–Pham–Yepremyan, and Wang, Trevisan and Raz–Reingold–Vadhan for the forbidden sums part. No Lean file for this slug was found on `main`, `research` or in open pull requests.

An agent reviewed the statements adversarially against the written proofs; this is not independent human review.
