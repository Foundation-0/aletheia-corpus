# Weighted Cauchy–Binet, Faddeev–LeVerrier and orientation

Take $N$ points $u_1,\dots,u_N$ in dimension $d$ with weights $w_i$, and let $S=\sum_i w_i\,u_iu_i^\top$. This study proves in Lean 4 that the weighted sum of all $p\times p$ Gram determinants of the points is a coefficient of $\det(I+\lambda S)$, that the matrices in the adjugate of $I+\lambda S$ follow the Faddeev–LeVerrier recursion, and exactly when a determinant can tell a point cloud from its mirror image.

## Main theorems

Write $e_p(S)=[\lambda^p]\det(I+\lambda S)$, $B_0=I$ and $B_m=e_m I-S\,B_{m-1}$. Statements and short proofs are in [PROOFS.md](PROOFS.md).

| Theorem | Lean name | Holds over |
| :--- | :--- | :--- |
| $e_p(S)=\sum_{\lvert I\rvert=p}\bigl(\prod_{i\in I}w_i\bigr)\det G_I$ | `weighted_cauchy_binet_charpoly` | any commutative ring |
| $\sum_{(i_1,\dots,i_p)}w_{i_1}\cdots w_{i_p}\det(u_{i_a}^\top u_{i_b})=p!\,e_p(S)$ | `ordered_tuple_pushforward` | any commutative ring |
| That sum is $0$ for $p>d$, term by term, for every $N$ | `pushforward_vanishes_above_dim` | any commutative ring |
| Cauchy–Binet; $\det G_I=\sum_J(\det u_{I,J})^2$ | `cauchy_binet`, `det_gram_eq_sum_sq` | any commutative ring |
| $w\ge0$ makes every term and every $e_p$ non-negative | `weighted_gram_pushforward_nonneg` | linearly ordered commutative rings |
| $\mathrm{adj}(I+\lambda S)=\sum_{m<d}\lambda^mB_m$ and $B_d=0$ | `adjugate_one_add_X_smul`, `cayley_hamilton_termination` | any commutative ring |
| $m\,e_m=\mathrm{tr}(S\,B_{m-1})$ for $m\ge1$ | `faddeev_leverrier_trace_recurrence` | any commutative ring |
| The determinant-free recursion computes every $e_m$ and $B_m$ | `faddeevLeVerrier_eq` | $\mathbb Q$-algebras |
| $\det(A+xy^\top)=\det A+y^\top\mathrm{adj}(A)\,x$ | `det_add_vecMulVec` | any commutative ring, any square $A$ |
| $\det(I+\lambda S)\,x^\top(I+\lambda S)^{-1}x=\sum_{m<d}\lambda^m\,x^\top B_mx$ | `thomson_schur_quadratic_resolvent` | $I+\lambda S$ invertible |
| $e_{p+1}(S+c\,xx^\top)=e_{p+1}(S)+c\,x^\top B_p(S)\,x$ | `detCoeff_add_rank_one`, `append_point_update` | any commutative ring |
| $x^\top B_p(S)\,x=\sum_{\lvert I\rvert=p}\bigl(\prod_{i\in I}w_i\bigr)\det G_{\{x\}\cup I}$ | `quadratic_eq_bordered_gram_sum` | any commutative ring |
| $\det M(XQ^\top)=\det Q\,\det M(X)$ with $\det Q=\pm1$ | `det_chirality_transform`, `det_covariant` | integral domains |
| Functions of $XX^\top$ cannot see a reflection; $\det M(X)\ne0$ can | `gram_blind_to_chirality`, `det_separates_mirror_image` | domains with $2\ne0$ |

The theorems use arbitrary finite index types. `FinForm.lean` restates the main ones for `Fin N` and `Fin d`.

## Scope

- **One factor of $M$ must be invariant.** If $M(X)=\frac1N\hat U(X)^\top F(X)$ and both $\hat U$ and $F$ rotate with the points, then $M(XQ^\top)=Q\,M(X)\,Q^\top$, and $\det M$ is unchanged by reflections (`moment_two_sided_blind`). The sign law needs $M(XQ^\top)=M(X)Q^\top$ or $Q\,M(X)$, which holds when exactly one factor is equivariant and the other is invariant (`moment_rightCovariant`, `moment_leftCovariant`).
- **$\det M(X)\neq0$ proves chirality; $\det M(X)=0$ proves nothing.** If some reflection fixes the labelled cloud $X$, then $\det M(X)=0$ for every such $M$ (`det_eq_zero_of_achiral`). This includes every cloud in a hyperplane, for example planar clouds in dimension three (`det_eq_zero_of_hyperplane`). The converse fails: $M=0$ satisfies the hypotheses.
- **Hypotheses on the ring.** $\det Q=\pm1$ fails without the domain hypothesis: $(3)$ is orthogonal over $\mathbb Z/8$ (`det_orthogonal_needs_domain`). In characteristic two, $+1$ and $-1$ coincide and nothing is separated.
- **Complexity statements are integer inequalities, not running times.** There are more $p$-subsets than the $Nd^2$ products that form $S$ whenever $2\le p\le N-2$ and $N>2d^2+1$ (`subset_count_dominates`). For $p=2$ this threshold is exact (`mul_lt_choose_two_iff`): for smaller $N$ the direct sum has no more terms. For $p=N-1$ there are only $N$ subsets (`subset_count_not_dominant`). Adding $d\cdot d^3$ for the recursion moves the threshold to $N>3d^2+1$ (`subset_count_dominates_total`).
- **Update cost.** $x^\top B_p x$ needs only the $e_k$ and the vectors $S^kx$ (`quadratic_eq_krylov_sum`), so updating all $d$ coefficients takes $d$ matrix–vector products, which is $O(d^2)$ per coefficient. This cost is an observation, not a Lean theorem.
- **The mathematics is classical.** Mathlib supplies the expansion of $\det(1+\lambda M)$ in principal minors, the Weinstein–Aronszajn identity and Cayley–Hamilton. A text search of Mathlib `v4.36.0` found no Cauchy–Binet theorem, and its matrix determinant lemma assumes $\det A$ is a unit; both are proved here. No wider literature search was done.

## Reproduce

Lean `v4.36.0` with Mathlib `v4.36.0`, and Python 3.11+ (standard library only).

```bash
lake exe cache get && lake build                       # warnings are errors
lake env lean VerifyAxioms.lean | diff axiom_audit.log -

# kernel replay; use one process per module
for m in Basic CauchyBinet Positivity Counting Faddeev Resolvent Chirality FinForm; do
  lake env leanchecker CauchyBinetFaddeev.$m || echo "FAILED $m"
done

python3 -I -B verify_cauchy_binet_faddeev.py --json | diff certificate.json -
python3 -I -O -B verify_cauchy_binet_faddeev.py --json | diff certificate.json -
python3 -I -B -W error verify_cauchy_binet_faddeev.py --json | diff certificate.json -
sha256sum -c SHA256SUMS
```

`VerifyAxioms.lean` prints the axioms of the 47 headline theorems, then checks every declaration in the package and fails if any depends on something other than `propext`, `Classical.choice` and `Quot.sound`.

`verify_cauchy_binet_faddeev.py` tests the same identities in exact rational arithmetic on random points, weights and orthogonal matrices for $d\le4$ (837 checks, under a second). It uses Leibniz determinants, cofactor adjugates and Gauss–Jordan inverses, and shares no code with the Lean proofs.
