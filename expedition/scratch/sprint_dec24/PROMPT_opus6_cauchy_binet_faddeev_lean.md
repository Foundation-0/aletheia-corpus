# Pure Mathematics Lean 4 Formalization Brief: Weighted Cauchy-Binet Pushforward, Faddeev-LeVerrier Resolvent Polynomial, and Orientation Chirality

You are working strictly in pure mathematics (multilinear algebra, determinant theory, characteristic polynomials, adjugate recurrences, and orthogonal/special-orthogonal group invariants) in Lean 4 (`v4.36.0` + Mathlib `v4.36.0`) with an independent zero-shared-code exact rational Python verification oracle.

## Target Package Layout
Create a self-contained Lean 4 package inside the current working directory (`$HOME/Projects/expedition/scratch/sprint_dec24/opus56_cauchy_binet_faddeev_lean/`), laid out cleanly for `Foundation-0/math0/studies/cauchy-binet-faddeev-pushforward/`. Do NOT commit or push to any git repo; leave all existing git repos clean.

Match the exact engineering & verification discipline of `opus56_d4_schureig_lean`:
- Clean `lakefile.toml` / `lean-toolchain` matching `v4.36.0` + Mathlib `v4.36.0`, warnings treated as errors.
- ZERO `sorry`, ZERO `admit`, ZERO `native_decide`, ZERO custom `axiom`.
- `#print axioms` audit on every headline theorem (`propext`, `Classical.choice`, `Quot.sound` only).
- `leanchecker` kernel replay one module per process (`rc=0`) + deliberately false negative-control theorem rejected.
- Zero-float exact rational Python oracle (`fractions.Fraction`, `int`, zero bare `assert`s, passing `-I -B`, `-I -O -B`, `-I -B -W error`, seeds 1, 2, 3 + single-edit mutant tests on a temporary script not shipped) + `sha256sum -c SHA256SUMS` OK + zero `__pycache__`.

## Mathematical Theorems to Formalize & Prove in Lean 4

Work over any commutative ring $R$ (and specialize to fields $\mathbb{Q}, \mathbb{R}$ where division by $m!$ or invertibility is needed).

### Part 1: Weighted Gram Pushforward & Cauchy-Binet Characteristic Expansion
Let $N, d \in \mathbb{N}$, vectors $u_1, \dots, u_N \in R^d$ (forming $U \in R^{d \times N}$ with columns $u_j$), and scalar weights $w_1, \dots, w_N \in R$. Define the weighted second-moment (scatter) matrix:
$$S = \sum_{j=1}^{N} w_j\, u_j u_j^\top \in R^{d \times d}.$$
1. **Weighted Rank-Sum Determinant Expansion (`weighted_cauchy_binet_charpoly`):**
   Prove in the polynomial ring $R[\lambda]$ that the coefficient of $\lambda^p$ in $\det(I_d + \lambda S)$ equals the exact weighted sum of $p \times p$ principal Gram minors over all $p$-subsets $I \subseteq \{1, \dots, N\}$:
   $$[\lambda^p] \det(I_d + \lambda S) = \sum_{\substack{I \subseteq \operatorname{Fin} N \\ |I| = p}} \left(\prod_{i \in I} w_i\right) \det(G_I),$$
   where $(G_I)_{a,b} = u_a^\top u_b$ is the $p \times p$ Gram matrix of $\{u_i : i \in I\}$.
2. **Ordered-Tuple Form (`ordered_tuple_pushforward`):**
   Over a $\mathbb{Q}$-algebra (or multiplying both sides by $p!$ over any commutative ring $R$), prove:
   $$\sum_{(i_1, \dots, i_p) \in (\operatorname{Fin} N)^p} w_{i_1} \cdots w_{i_p} \det\bigl([u_{i_a}^\top u_{i_b}]_{a,b}\bigr) = p! \cdot [\lambda^p] \det(I_d + \lambda S).$$
   (Note: tuples with repeated indices have singular Gram matrix $\det = 0$, and distinct-index tuples group into $p!$ permutations per $p$-subset $I$!)
3. **Vanishing Beyond Ambient Dimension (`pushforward_vanishes_above_dim`):**
   Prove that for every $p > d$, the weighted $p$-tuple Gram determinant sum vanishes identically (`= 0`), independent of $N$!
4. **Non-Negativity & Exact $O(N^p) \to O(N d^2)$ Algebraic Reduction:**
   Over an ordered ring / $\mathbb{R}$, if $w_j \ge 0$ for all $j$, prove every term $\left(\prod_{i \in I} w_i\right) \det(G_I) \ge 0$ and $[\lambda^p]\det(I_d + \lambda S) \ge 0$ (using Gram PSD / Cauchy-Binet square sum $\det(G_I) = \sum_{|J|=p} (\det U_{J,I})^2 \ge 0$). Also prove an exact integer complexity-dominance theorem comparing $\binom{N}{p}$ vs $N d^2$ for fixed $d$ and $p \ge 2$!

### Part 2: Faddeev-LeVerrier Adjugate-Resolvent Polynomial & Thomson-Schur Identity
Let $S \in R^{d \times d}$ (over a $\mathbb{Q}$-algebra or commutative ring with rational scalars $e_k$ defined cleanly).
1. **Exact Adjugate Polynomial Expansion (`adjugate_one_add_X_smul`):**
   Define the scalar coefficients $e_0, \dots, e_d \in R$ by $\det(I_d + \lambda S) = \sum_{k=0}^{d} e_k(S) \lambda^k$ and the matrix sequence $B_0(S), \dots, B_{d-1}(S) \in R^{d \times d}$ by the exact recurrence:
   $$B_0(S) = I_d, \qquad B_m(S) = e_m(S)\, I_d - S\, B_{m-1}(S) \quad (m \ge 1).$$
   Prove the **Exact Adjugate Identity in $M_d(R[\lambda])$**:
   $$\operatorname{adj}(I_d + \lambda S) = \sum_{m=0}^{d-1} \lambda^m B_m(S)$$
   and directly verify the polynomial factorization
   $$(I_d + \lambda S) \left(\sum_{m=0}^{d-1} \lambda^m B_m(S)\right) = \det(I_d + \lambda S)\, I_d$$
   together with **Cayley-Hamilton Termination**: $B_d(S) = e_d(S) I_d - S B_{d-1}(S) = 0$!
2. **Newton-Faddeev Trace Recurrence (`faddeev_leverrier_trace_recurrence`):**
   Over a $\mathbb{Q}$-algebra (or ring where $m$ is non-zero-divisor / via $m \cdot e_m(S)$), prove the exact trace identity:
   $$m \cdot e_m(S) = \operatorname{tr}\!\bigl(S\, B_{m-1}(S)\bigr) \qquad (1 \le m \le d)$$
   (verify the sign carefully: check $m=1$: $1 \cdot e_1(S) = \operatorname{tr}(S I_d) = \operatorname{tr}(S)$; check $m=2$: $\operatorname{tr}(S (e_1 I_d - S)) = e_1 \operatorname{tr}(S) - \operatorname{tr}(S^2) = (\operatorname{tr} S)^2 - \operatorname{tr}(S^2) = 2 e_2(S)$! The sign is exact `+`!!).
3. **Thomson-Schur Quadratic Resolvent Pushforward (`thomson_schur_quadratic_resolvent`):**
   For any $u \in R^d$ and any $\lambda$ such that $I_d + \lambda S$ is invertible (over a field $K$), prove:
   $$\det(I_d + \lambda S)\, u^\top (I_d + \lambda S)^{-1} u = \sum_{m=0}^{d-1} \lambda^m\, u^\top B_m(S) u.$$
   Also prove the **Matrix Determinant Lemma / Rank-1 Bordering Identity** relating $u^\top \operatorname{adj}(I_d + \lambda S) u$ directly to the coefficient of $\mu$ in $\det(I_d + \lambda S + \mu u u^\top)$:
   $$\det(I_d + \lambda S + \mu u u^\top) = \det(I_d + \lambda S) + \mu\, u^\top \operatorname{adj}(I_d + \lambda S) u!$$
   (Which proves in one stroke that adding a new weighted point $u$ shifts every $e_p$ by $\lambda^{p-1} u^\top B_{p-1}(S) u$, giving the exact incremental $O(d^2)$ update rule!)

### Part 3: Exact $O(d)$ vs $SO(d)$ Orientation Chirality Separation
Let $X \in R^{N \times d}$ and $F \in R^{N \times d}$ be equivariant coordinate arrays with $M(X) = \frac{1}{N} \hat{U}(X)^\top F(X) \in R^{d \times d}$ (or general bilinear equivariant matrix functional satisfying $M(X Q^\top) = Q M(X)$ or $M(X Q^\top) = M(X) Q^\top$ under right orthogonal action $Q \in O(d)$).
1. **Exact Determinant Chirality Law (`det_chirality_transform`):**
   For any $Q \in O(d)$ ($Q^\top Q = I_d$), prove $\det(Q) \in \{-1, +1\}$, and if $M$ transforms covariantly ($M' = M Q^\top$ or $Q M$), then:
   $$\det(M') = \det(Q)\,\det(M).$$
   Hence $\det(M)$ is strictly invariant under $SO(d)$ ($\det Q = +1$) and strictly sign-reversing (pseudoscalar) under improper reflections $O(d) \setminus SO(d)$ ($\det Q = -1$).
2. **Gram Invariance Obstruction (`gram_blind_to_chirality`):**
   Prove that every Gram-matrix function $G(X) = X X^\top$ satisfies $G(X Q^\top) = G(X)$ for ALL $Q \in O(d)$ (including reflections with $\det Q = -1$). Therefore NO function depending solely on pairwise inner products / Gram matrix $X X^\top$ (nor any polynomial in $S$'s eigenvalues alone) can distinguish a chiral point cloud $X$ from its mirror image $X R^\top$ ($\det R = -1$), whereas the signed determinant functional $\det(M(X))$ separates them whenever $\det(M(X)) \neq 0$!

## Verification & Receipt
Write a crisp, mathematically honest receipt (Qualifications, full `#print axioms` table, `leanchecker` replay table, Python oracle & mutant results, `SHA256SUMS`) to `$HOME/Projects/expedition/scratch/sprint_dec24/OPUS56_CAUCHY_BINET_FADDEEV_RECEIPT.md`.
