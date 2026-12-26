# Orthogonal rigidity of spectral subspaces and exact information saturation

Two groups of exact finite-dimensional results, proved in Lean 4.

- **Matrices.** When does an optimum over matrices with orthonormal columns determine its solution up to a rotation? For the top-$k$ eigenspace of a symmetric matrix, exactly when $\lambda_k > \lambda_{k+1}$.
- **Information.** How much can side information $E$ raise what is known about $X$? For finite distributions the budget $I(X;E\mid Y)$ is an upper bound under a Markov hypothesis, the slack has a closed form, and two examples on two coins show what goes wrong when the conditioning is changed.

## Main theorems

Short proofs are in [PROOFS.md](PROOFS.md).

| Statement | Lean name |
| :--- | :--- |
| $QQ^\top=1$: $Q^\top$ is an isometric right inverse; $Q^\top Q$ is the orthogonal projection onto its range, of trace $d$ | `stiefel_transpose_isometry`, `stiefel_projector` |
| $\lVert A-BQ\rVert_F^2 = 2k-2\operatorname{tr}(Q^\top B^\top A)$ | `procrustes_frobenius_eq` |
| $\operatorname{tr}(Q^\top B^\top A)\le\sum\sigma_j$, attained at $Q=UV^\top$ | `procrustes_von_neumann_bound` |
| The singular value decomposition exists, so the minimum $2k-2\sum\sigma_j$ is always attained | `exists_svd`, `procrustes_isLeast` |
| Ky Fan: $\operatorname{tr}(X^\top KX)\le\lambda_1+\dots+\lambda_k$, attained, for every $k\le n$ | `ky_fan_le`, `ky_fan_attained` |
| If $\lambda_k>\lambda_{k+1}$, two maximisers satisfy $V=UQ$ for exactly one $Q\in O(k)$, namely $U^\top V$; the maximisers are one $O(k)$ orbit | `spectral_gap_orthogonal_rigidity`, `maximizers_eq_orbit` |
| If $\lambda_k=\lambda_{k+1}$, two maximisers with different column spaces exist, for every such $K$ and explicitly for $\mathrm{diag}(2,1,1)$ | `gap_collapse_nonunique`, `spectral_gap_collapse_nonunique` |
| Hence the maximising subspace is unique iff $\lambda_k>\lambda_{k+1}$ | `unique_maximizer_iff_gap` |
| $(UG)(WG^{-\top})^\top=UW^\top$ for $G\in GL(k)$; norms are unbounded already on $SL(k)$ for $k\ge2$, and fixed on $O(k)$ | `gl_gauge_unbounded_distortion`, `gauge_distorts_every_nonzero` |
| $I(A;B\mid C)\ge0$, with equality iff $A\perp B\mid C$ on the support of $C$ | `FinDist.condMutualInfo_nonneg_iff` |
| $I(X;E\mid Y)-(I(X;Z)-I(X;Y)) = I(X;(Y,E)\mid Z)-I(X;Z\mid Y,E)$ | `FinDist.info_chain_identity` |
| If $X\to(Y,E)\to Z$: $I(X;Z)-I(X;Y)\le I(X;E\mid Y)\le\log\lvert\mathcal E\rvert$, with equality on the left iff $X\to Z\to(Y,E)$ | `FinDist.info_side_budget_saturation` |
| An action that adds $0$ given the full prefix appears to add $\log 2$ when an earlier action is omitted | `prefix_omission_paradox` |
| Bijections of $Y$ preserve $I(X;Y)$ but can lower $H(X\mid Y_2)$ from $\log2$ to $0$ | `fiber_bijection_mi_conserved_coord_collapse` |

## Scope

- **Indices are zero-based.** $\lambda_k$ is `sortedEig hK ⟨k - 1, _⟩`. `sortedEig` is Mathlib's decreasing eigenvalue list, and `IsEigendecomposition.eq_sortedEig` shows that any decreasing orthogonal diagonalisation gives the same list.
- **The rigidity theorem needs $0<k<n$**, since otherwise there is no $\lambda_{k+1}$.
- **$UV^\top$ is a minimiser, not necessarily the only one.** It need not be unique when $B^\top A$ is singular.
- **The conservation law needs its Markov hypothesis.** The oracle includes a distribution without it for which the inequality fails.
- **Random variables are functions on a finite sample space**, which includes every finite joint distribution. Logarithms are natural. $\mathcal E$ is automatically nonempty.
- **The two-coin results are examples.** They do not say that omitting a prefix always inflates the reading.
- **The mathematics is classical** (Schönemann, von Neumann, Ky Fan, Gibbs, Shannon). The contribution is the formalization; no literature search for earlier formalizations was done.

## Reproduce

Lean `v4.36.0` with Mathlib `v4.36.0`, and Python 3.11+ (standard library only).

```bash
lake exe cache get && lake build                       # warnings are errors
lake env lean VerifyAxioms.lean | diff axiom_audit.log -

# kernel replay, one process per module
for m in Stiefel Procrustes Spectral Gauge InfoBasic Saturation Paradox; do
  lake env leanchecker StiefelSaturation.$m || echo "FAILED $m"
done

python3 -I -B verify_stiefel_saturation.py --json | diff certificate.json -
python3 -I -O -B verify_stiefel_saturation.py --json | diff certificate.json -
python3 -I -B -W error verify_stiefel_saturation.py --json | diff certificate.json -
sha256sum -c SHA256SUMS
```

`VerifyAxioms.lean` prints the axioms of the 37 headline theorems, then checks every declaration in the package and fails if any depends on something other than `propext`, `Classical.choice` and `Quot.sound`.

`verify_stiefel_saturation.py` tests the same statements independently on random rational instances (1749 checks, under a second). Orthogonal matrices come from the Cayley transform. Entropies are stored as rational combinations of $\log p$ for primes $p$, so equality and sign are decided exactly.
