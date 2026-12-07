# Active Mathematical Steelman & Adversarial Audit Request (`caelis-continuum-inversion-v1`)

**CRITICAL EXECUTION RULE:** Do **NOT** call `shell_command`, `read_file`, `glob`, or ANY tools! Every definition and equation is 100% self-contained below. Calling shell commands in read-only mode will abort your turn with `permission_denied`. Reason purely mathematically and write your complete 4-part response directly as text!

Please rigorously check, attack for hidden edge cases or counterexamples, and sharpen the following **four theorems** (plus advise on the cleanest axiom-free Pure-`Init` Lean `4.36.0` polynomial/inductive proof structure over `Int` with zero `Mathlib`):

## Theorem 1 — Continuum Faddeev–LeVerrier $p$-Simplex Factorization ($O(N^p) \to O(N d^2)$)
Let $u_1, \dots, u_N \in R^d$ over any commutative ring $R$ (or $\mathbb{Q}$), with weights $w_1, \dots, w_N \in R$, and define the $d \times d$ continuum second-moment operator
$$S := \sum_{j=1}^N w_j\, u_j u_j^\top \in R^{d \times d}.$$
Define the elementary symmetric polynomials $e_p(S) := [\lambda^p]\det(I_d + \lambda S)$ and Faddeev–LeVerrier adjugate matrices $B_0(S) = I_d$, $B_m(S) = \sum_{r=0}^m (-1)^r e_{m-r}(S) S^r = e_m(S) I_d - S B_{m-1}(S)$.
1. **Global $p$-Simplex Identity:**
   $$\sum_{i_1, \dots, i_p = 1}^N w_{i_1}\cdots w_{i_p} \det G(u_{i_1}, \dots, u_{i_p}) = p!\, e_p(S),$$
   and for $p = 3$: $\sum_{i,j,k=1}^N w_i w_j w_k \det G(u_i, u_j, u_k) = (\operatorname{tr} S)^3 - 3(\operatorname{tr} S)\operatorname{tr}(S^2) + 2\operatorname{tr}(S^3) = 6\,e_3(S)$.
   For $p > d$, $e_p(S) = 0$, so the sum vanishes identically!
2. **Per-Node $(m+1)$-Simplex Marginal Identity:** For every query vector $u \in R^d$ and every $m \ge 0$:
   $$\sum_{j_1, \dots, j_m = 1}^N w_{j_1}\cdots w_{j_m} \det G(u, u_{j_1}, \dots, u_{j_m}) = m!\, u^\top B_m(S)\, u.$$
   In particular, at $m = 2$ (3-body Cayley-Menger node marginal):
   $$\sum_{j,k=1}^N w_j w_k \det G(u, u_j, u_k) = \|u\|^2\left[(\operatorname{tr} S)^2 - \operatorname{tr}(S^2)\right] - 2(\operatorname{tr} S)(u^\top S u) + 2(u^\top S^2 u).$$
3. **Per-Pair 3-Body Marginal:**
   $$\sum_{k=1}^N w_k \det G(u_i, u_j, u_k) = (\|u_i\|^2\|u_j\|^2 - g_{ij}^2)\operatorname{tr}(S) - \|u_j\|^2(u_i^\top S u_i) + 2 g_{ij}(u_i^\top S u_j) - \|u_i\|^2(u_j^\top S u_j).$$

**Attack Questions on Theorem 1:**
- Does $(1)$ and $(2)$ hold over `Int` WITHOUT division by $p!$ or $2$ when written in the cleared trace-polynomial form (e.g. $2 B_2(S) = ((\operatorname{tr} S)^2 - \operatorname{tr}(S^2)) I_d - 2(\operatorname{tr} S) S + 2 S^2$)? Check whether $2 e_2(S) = (\operatorname{tr} S)^2 - \operatorname{tr}(S^2)$ is ALWAYS even over `Int` for ANY matrix $S \in \mathbb{Z}^{d \times d}$!
- What happens in `Caelis-v1`'s `CayleyTriangleEdgeUpdate` when edge weights depend on $(i, k)$ and $(k, j)$, i.e., $\sum_k \det G_{ijk} a_{ik} b_{kj}$? When $a_{ik}, b_{kj}$ are unstructured dense $N \times N$ matrices, can $\sum_k \det G_{ijk} a_{ik} b_{kj}$ beat matrix-multiplication complexity $O(N^\omega)$, vs when $a_{ik} = \langle \phi(x_i), \psi(x_k)\rangle$ has rank $r$ (giving $O(N d^2 r^2)$ strictly linear in $N$)? State the exact fine-grained complexity dichotomy!

## Theorem 2 — Unification with Schur Complement (`C1`) & Thomson DtN Effective Resistance (`C2`)
For invertible $I_d + \lambda S$, consider the bordered $(d+1)\times(d+1)$ block matrix $\mathcal{L}_\lambda(u; S) = \begin{pmatrix} I_d + \lambda S & u \\ u^\top & \|u\|^2 \end{pmatrix}$.
1. Its Schur complement is $\|u\|^2 - u^\top (I_d + \lambda S)^{-1} u$, and clearing denominators by $\det(I_d + \lambda S)$ gives:
   $$\det(I_d + \lambda S)\, u^\top (I_d + \lambda S)^{-1} u = u^\top \operatorname{adj}(I_d + \lambda S)\, u = \sum_{m=0}^{d-1} \lambda^m\, u^\top B_m(S)\, u.$$
2. Thus the Thomson/ridge leverage quadratic form $u^\top (I_d + \lambda S)^{-1} u$ is literally the normalized generating function of all $k$-simplex Cayley-Menger node marginals ($k = 1, \dots, d$).

**Attack Questions on Theorem 2:**
- Verify the exact polynomial identity $(I_d + \lambda S) \sum_{m=0}^{d-1} \lambda^m B_m(S) = \left(\sum_{p=0}^d \lambda^p e_p(S)\right) I_d$ using Cayley-Hamilton $B_d(S) = 0$ — is there any missing hypothesis (e.g. symmetry of $S$ vs arbitrary $d \times d$ matrix $S$)?

## Theorem 3 — Exact $O(N d^2)$ Signed $SO(d)$ Chiral Krylov-Jacobian Determinant (`det(U^T F)`)
Let $F(U) \in R^{N \times d}$ have $O(d)$-invariant, $S_N$-equivariant columns $f_{j,r} = u_j^\top S^r u_j$ ($r = 0, \dots, d-1$), and $M(U) = U^\top F(U) = \sum_{j=1}^N u_j \mathbf{f}_j^\top \in R^{d \times d}$.
- By Cauchy-Binet, $\det M(U) = \sum_{1 \le i_1 < \dots < i_d \le N} \det[u_{i_1},\dots,u_{i_d}] \det[\mathbf{f}_{i_1},\dots,\mathbf{f}_{i_d}]$.
- $\det M(P_\pi U) = \det M(U)$ for all $\pi \in S_N$, and $\det M(U Q^\top) = \det(Q)\det M(U)$ for all $Q \in O(d)$.

**Attack Questions on Theorem 3 (CRITICAL!):**
- **Degeneracy Trap Check!** What happens to $f_{j,r} = u_j^\top S^r u_j$ when $S = \frac{1}{N} I_d$ (an **isotropic** frame / spherical 2-design, SUCH AS `E2` Class 0 in `benchmarks.py:283-294`?!)?!
  WAIT: CHECK THIS CAREFULLY!! If $S$ has repeated eigenvalues (or $S \propto I_d$, or $\|u_j\| = 1$ so $f_{j,0} = \|u_j\|^2 = 1$ for all $j$, AND if $S$ has $< d$ distinct eigenvalues, then $\{I_d, S, S^2, \dots, S^{d-1}\}$ are LINEARLY DEPENDENT!!), DOES $\det M(U)$ VANISH IDENTICALLY ON ISOTROPIC OR DEGENERATE-SPECTRUM CHIRAL POINT CLOUDS?!
  If YES, how do we repair/strengthen the $O(N d^2)$ chiral invariant when $S$ is isotropic (e.g., higher-degree Gram tensor moments $\sum_k g_{jk}^3 u_k$, or 3rd-order symmetric tensor contraction $c_{j, m} = \sum_k \langle u_j, u_k\rangle^m$, which uses the **4th/6th spherical moments** NOT reducible to $S$!!)?! Please test this explicitly and give the exact sharpest $O(N d^2)$ or $O(N^2 d)$ $SO(d)$-chiral invariant that works EVEN when $S = \frac{1}{d} I_d$!

## Theorem 4 — Quotient-Collapse Null-Variance Distortion (`E4a = 0.1083` & `0.017..0.558` Swing) + `E1` 4-Node Critical-Pair Diamond
1. Check our derivation that for an exact $K$-class quotient-invariant representation + twin orbit regularization trained on uniformly shuffled labels, OOD accuracy converges to $A_{\mathrm{null}}(f) = \frac{1}{K}\sum_{c=0}^{K-1} \mathbf{1}[f(c)=c]$ with $\mathbb{E}[A_{\mathrm{null}}] = 1/K$ and $O(1)$ variance $\frac{K-1}{K^3}$ (iid argmax) or $\frac{1}{K^2}$ (balanced derangement/permutation), independent of $N_{\mathrm{ood}}$, giving $\mathbb{P}(A_{\mathrm{null}}=0) \in [31.6\%, 37.5\%]$ and $\mathbb{P}(A_{\mathrm{null}} \ge 0.50) \in [26.2\%, 29.2\%]$ at $K = 4$. Check tie-breaking / finite-$N_{\mathrm{tr}}$ multinomial correlation!
2. On `E1` (order-4 magma associativity on the 16-triple graph): verify why $(x * y) * z = x * (y * z)$ is a 4-node critical-pair quadrangle $(t_1, t_2, t_3, t_4)$, why `Caelis-v1` Block 0 feeds node-only `x` into `det_g` BEFORE `edge -> node` fusion, and propose the cleanest exact operator fix to push `E1` from `0.9500` toward `1.0000`!

Return a concise, equation-exact mathematical critique answering all four sections.
