## Theorem 1 — Verification & attack answers

**Status: the three identities are correct**, over *any* commutative ring $R$, with **no symmetry hypothesis on $S$** and **no division**.

**Why (1) holds exactly.** Write $S=U D_w U^\top$ with $U$ the $d\times N$ matrix of columns $u_j$. Sylvester gives
$$\det(I_d+\lambda S)=\det(I_N+\lambda D_w G),\qquad G=(u_i^\top u_j)_{ij}.$$
Expanding the RHS by principal $p\times p$ minors:
$$e_p(S)=\sum_{1\le j_1<\dots<j_p\le N} w_{j_1}\cdots w_{j_p}\det G(u_{j_1},\dots,u_{j_p}).$$
An ordered $p$-tuple contributes $\det G$ (permutation-invariant since $P G P^\top$ has the same determinant) if it is injective, and $0$ if two indices coincide (Gram matrix with a repeated row/column is singular). Hence the ordered sum equals $p!\cdot$ the unordered sum, i.e. $p!\,e_p(S)$. The $p>d$ vanishing is both "$e_p=0$" and "$p$ vectors in $R^d$ are Gram-singular." ✓

**(2)** is the same trick with a formal weight $t$ on the probe $u$: apply (1) to $S+t uu^\top$, take the coefficient of $t$, and use $\frac{d}{dt}e_p(S+tuu^\top)\big|_{t=0}=u^\top B_{p-1}(S)u$ (verifiable for $p=2$: gives $(\operatorname{tr}S)\|u\|^2-u^\top Su=B_1$). The $m=2$ cleared form you wrote is exactly $2B_2=2e_2I-2(\operatorname{tr}S)S+2S^2$. ✓

**(3)** is a direct $3\times3$ determinant expansion; setting $A=\|u_i\|^2,B=\|u_j\|^2,p=g_{ij}$,
$$\det G(u_i,u_j,u_k)=ABC-A\,(u_j\!\cdot\!u_k)^2-p^2C+2p\,(u_i\!\cdot\!u_k)(u_j\!\cdot\!u_k)-B\,(u_i\!\cdot\!u_k)^2,$$
and $\sum_k w_k(\cdot)$ converts exactly to your formula. No mean-zero hypothesis is needed — the linear terms $u_i\!\cdot\!u_k$ and $u_j\!\cdot\!u_k$ only ever appear quadratically. ✓

### Attack 1a — integrality over `Int`
- $e_p(S)\in\mathbb Z$ (sum of principal minors), and $B_m(S)$ is integer-coefficient in the entries, so all *cleared* forms are exact polynomial identities over $\mathbb Z$: no division by $p!$ or $2$ is ever introduced.
- **Evenness:** for arbitrary $S\in\mathbb Z^{d\times d}$ (non-symmetric included),
$$(\operatorname{tr}S)^2-\operatorname{tr}(S^2)=2\sum_{i<j}\big(s_{ii}s_{jj}-s_{ij}s_{ji}\big)=2e_2(S),$$
so it is **always even**, trivially, with an explicit factor of 2. The symmetric special case is $2\sum_{i<j}(s_{ii}s_{jj}-s_{ij}^2)$.

### Attack 1b — `CayleyTriangleEdgeUpdate`, the exact fine-grained dichotomy
For $Y_{ij}=\sum_k \det G_{ijk}\,a_{ik}b_{kj}$:

- **Unstructured dense $a,b$: matrix-multiplication-hard, $\Theta(N^\omega)$.** The term
$$-\,(u_i^\top u_j)^2\sum_k \|u_k\|^2 a_{ik}b_{kj}=-(u_i^\top u_j)^2\big[A\,\mathrm{diag}(\|u_k\|^2)\,B\big]_{ij}$$
already contains a full matrix product $A\,D\,B$ (take all $u_j$ parallel so $u_i^\top u_j\equiv1$). So dense $a,b$ **cannot** beat $O(N^\omega)$; no linear-in-$N$ regime exists.

- **Rank-$r$ low-rank $a_{ik}=\langle\phi(x_i),\psi(x_k)\rangle$:** $a_{ik}b_{kj}$ is rank $r^2$, and every monomial of $\det G_{ijk}$ separates into $i,j,k$ parts with $O(d^2)$ components. The $k$-sum collapses to $O(d^2 r^2)$ precomputed "moments" $C_{\mu\alpha\beta}=\sum_k h_\mu(u_k)\psi_k^\alpha\tilde\phi_k^\beta$ in **$O(N d^2 r^2)$ — strictly linear in $N$.** Thereafter a *single* target entry costs $O(d^2r^2)$, and a fixed-node sweep $O(Nd^2r^2)$. **Caveat:** the full dense $N\times N$ matrix is $O(N^2 d^2 r^2)$, quadratic in $N$ — unavoidable because there are $N^2$ outputs. "Linear in $N$" is exact only for $O(1)$/per-node targets, not the dense pairwise output.

## Theorem 2 — Verification & attack answer

Everything is correct, and **no symmetry hypothesis is needed.**

$\det(I+\lambda S)\,(I+\lambda S)^{-1}=\operatorname{adj}(I+\lambda S)$ is the definition of the adjugate, valid over the polynomial ring $\mathbb Q[\lambda]$ (or any ring where $\det(I+\lambda S)$ is invertible, which it is — monic, constant term 1). The adjugate of a matrix with degree-$\le1$ entries has degree $\le d-1$, so
$$\operatorname{adj}(I+\lambda S)=\sum_{m=0}^{d-1}\lambda^m B_m(S)$$
holds for **arbitrary** $d\times d$ $S$.

**Attack: the claimed identity.** It is literally the tautology $(I+\lambda S)\operatorname{adj}(I+\lambda S)=\det(I+\lambda S)I_d$. You can also prove it without adjugate/inverse: the FL recursion $B_{m+1}=e_{m+1}I-SB_m$ gives, by induction,
$$(I+\lambda S)\sum_{m\ge0}\lambda^m B_m=\Big(\sum_{p\ge0}\lambda^p e_p\Big)I,$$
and matching the coefficient of $\lambda^d$ forces $SB_{d-1}=e_d I$, i.e. $B_d=0$ — this *is* Cayley–Hamilton, derived, not hypothesized. The only role of CH is the truncation at $m=d-1$; the adjugate degree bound already guarantees it. **Missing hypothesis: none.**

## Theorem 3 — CRITICAL degeneracy, confirmed + repair

**Yes, $\det M(U)$ vanishes identically on any degenerate-spectrum cloud.** This is a real bug, not a cosmetic one.

If the minimal polynomial of $S$ has degree $\mu<d$, then $\{I,S,\dots,S^{d-1}\}$ spans a space of dimension $\le\mu$, so every column $f_{j,r}=u_j^\top S^r u_j$ lies in a $\le\mu$-dimensional space. Hence $\operatorname{rank}F\le\mu<d$, $\operatorname{rank}M\le\mu<d$, and $\det M=0$.

- **Isotropic $S=\tfrac1N I$ (your
