# Proofs

Matrices are real. $\lVert M\rVert_F^2=\sum M_{ij}^2=\operatorname{tr}(M^\top M)$ is `frobSq`, shown equal to the square of Mathlib's Frobenius norm (`frobSq_eq_norm_sq`). Lean names are in `code`.

## 1. Orthonormal rows (`Stiefel.lean`)

Let $QQ^\top=1_d$. Then $Q(Q^\top s)=s$ and $\langle Q^\top s,Q^\top t\rangle=\langle s,QQ^\top t\rangle=\langle s,t\rangle$ (`stiefel_transpose_isometry`).

For $P=Q^\top Q$: $P^\top=P$, $P^2=Q^\top(QQ^\top)Q=P$, and $\operatorname{tr}P=\operatorname{tr}(QQ^\top)=d$. Since $PQ^\top=Q^\top$, $P$ fixes the range of $Q^\top$. Since $Q(x-Px)=0$, the residual is orthogonal to that range, which gives Pythagoras (`stiefel_projector`).

## 2. Procrustes (`Procrustes.lean`)

Expanding $\operatorname{tr}\big((A-BQ)^\top(A-BQ)\big)$ with $A^\top A=(BQ)^\top(BQ)=1_k$ gives $2k-2\operatorname{tr}(Q^\top B^\top A)$ (`procrustes_frobenius_eq`).

Let $B^\top A=U\operatorname{diag}(\sigma)V^\top$. By cyclicity $\operatorname{tr}(Q^\top B^\top A)=\sum_j\sigma_jR_{jj}$ with $R=V^\top Q^\top U$ orthogonal. The columns of $R$ are unit vectors, so $R_{jj}\le1$, and $\sigma_j\ge0$ gives the bound. For $Q=UV^\top$, $R=1$ and equality holds (`procrustes_von_neumann_bound`).

**Existence of the decomposition** (`exists_svd`). Take an orthonormal eigenbasis $v_i$ of $M^\top M$ with eigenvalues $l_i\ge0$ and set $\sigma_i=\sqrt{l_i}$. The vectors $Mv_i/\sigma_i$ with $\sigma_i\neq0$ are orthonormal; extend them to an orthonormal basis $u_i$. If $\sigma_i=0$ then $\lVert Mv_i\rVert^2=l_i=0$, so $Mv_i=\sigma_iu_i$ for all $i$. The minimum is therefore always attained (`procrustes_isLeast`).

## 3. Ky Fan and rigidity (`Spectral.lean`)

Write $K=W\operatorname{diag}(\lambda)W^\top$ with $W$ orthogonal and $\lambda$ decreasing. Let $X^\top X=1_k$, $Y=W^\top X$ and $\Pi=YY^\top$. Then $\Pi$ is a symmetric idempotent of trace $k$, so $\Pi_{ii}=\sum_j\Pi_{ij}^2$, hence $0\le\Pi_{ii}\le1$, and $\operatorname{tr}(X^\top KX)=\sum_i\lambda_i\Pi_{ii}$. For every $\mu$,

$$\sum_{i\le k}\lambda_i-\operatorname{tr}(X^\top KX)=\sum_{i\le k}(\lambda_i-\mu)(1-\Pi_{ii})+\sum_{i>k}(\mu-\lambda_i)\Pi_{ii}$$

(`deficit_eq`), because the terms in $\mu$ cancel by $\sum_i\Pi_{ii}=k$.

**Bound.** Choose $\mu$ with $\lambda_i\ge\mu$ for $i\le k$ and $\lambda_i\le\mu$ for $i>k$. Every term is nonnegative (`ky_fan_le`). The first $k$ columns of $W$ attain it (`ky_fan_attained`).

**Rigidity.** If $\lambda_k>\mu>\lambda_{k+1}$ and $X$ attains the bound, every term vanishes, so $\Pi_{ii}=1$ for $i\le k$ and $\Pi_{ii}=0$ for $i>k$. Then $\Pi_{ii}=\sum_j\Pi_{ij}^2$ forces all off-diagonal entries to vanish, so $XX^\top=W\operatorname{diag}(1_{i\le k})W^\top$ does not depend on $X$ (`maximizer_projector`). For two maximisers $UU^\top=VV^\top$, hence $V=VV^\top V=U(U^\top V)$, and $U^\top V$ is orthogonal. If $V=UQ$ then $Q=U^\top V$, which gives uniqueness (`eq_mul_of_projector_eq`, `spectral_gap_orthogonal_rigidity`). Conversely $UQ$ attains the bound for every $Q\in O(k)$ (`maximizers_eq_orbit`).

**Collapse.** If $\lambda_k=\lambda_{k+1}$, compare the eigenvector frames $(w_1,\dots,w_{k-1},w_k)$ and $(w_1,\dots,w_{k-1},w_{k+1})$. Both attain the bound, but $w_{k+1}$ is orthogonal to the first frame and so is not in its span (`gap_collapse_nonunique`). `spectral_gap_collapse_nonunique` is the case $\mathrm{diag}(2,1,1)$, $k=2$, with all matrices written out.

## 4. Gauge (`Gauge.lean`)

$(UG)(WG^{-\top})^\top=UGG^{-1}W^\top=UW^\top$. For $G_s=\operatorname{diag}(s,s^{-1},1,\dots,1)$, $\det G_s=1$ and $\lVert G_s\rVert_F^2=s^2+s^{-2}+k-2\to\infty$; if $U^\top U=1$ then $\lVert UG_s\rVert_F=\lVert G_s\rVert_F$. For orthogonal $Q$, $\lVert UQ\rVert_F^2=\operatorname{tr}(UQQ^\top U^\top)=\lVert U\rVert_F^2$ (`gl_gauge_unbounded_distortion`). For any $U\ne0$, stretching a nonzero column and shrinking another shows that $\lVert UG\rVert_F$ is unbounded over $SL(k)$ (`gauge_distorts_every_nonzero`).

## 5. Finite information (`InfoBasic.lean`, `Saturation.lean`)

The definitions are $H(X)=-\sum p\log p$, $H(X\mid Y)=-\sum p(x,y)\log\frac{p(x,y)}{p(y)}$, $I(X;Y)=H(X)-H(X\mid Y)$ and $I(X;Z\mid Y)=H(X\mid Y)-H(X\mid Y,Z)$. Two checks on the definition of $H(X\mid Y)$: it equals $H(X,Y)-H(Y)$ and $\sum_yp(y)H(X\mid Y=y)$ (`condEntropy_eq`, `condEntropy_eq_avg`).

**Gibbs.** If $p,q\ge0$ have equal mass and $q_i=0\Rightarrow p_i=0$, then $\log x\le x-1$ gives $p_i\log\frac{p_i}{q_i}\ge p_i-q_i$, strictly unless $p_i=q_i$. Summing, $\sum p\log\frac pq\ge0$ with equality iff $p=q$ (`gibbs`).

**Conditional mutual information.** $I(A;B\mid C)=\sum p(a,b,c)\log\frac{p(a,b,c)}{q(a,b,c)}$ with $q=p(a,c)p(b,c)/p(c)$, and $q$ has mass one (`condMutualInfo_eq_relEntropy`, `sum_condProd`). Gibbs gives nonnegativity, and equality iff $p=q$, which is $p(a,b\mid c)=p(a\mid c)p(b\mid c)$ whenever $p(c)\ne0$ (`condMutualInfo_nonneg_iff`).

**Identity.** Both sides equal $H(X\mid Z)-H(X\mid Y,E)$ after cancelling, using $H(X\mid Z,(Y,E))=H(X\mid(Y,E),Z)$ (`info_chain_identity`). If $I(X;Z\mid Y,E)=0$, the gap is $I(X;(Y,E)\mid Z)\ge0$, which vanishes iff $X\perp(Y,E)\mid Z$ (`info_side_budget_saturation`).

**Budget.** By symmetry $I(X;E\mid Y)=H(E\mid Y)-H(E\mid Y,X)\le H(E\mid Y)$, and Gibbs with $q(e,y)=p(y)/|\mathcal E|$ gives $H(E\mid Y)\le\log|\mathcal E|$ (`condMutualInfo_le_log_card`).

## 6. Two coins (`Paradox.lean`)

Let $(X,S)$ be uniform on two bits. The pairs $(X,S)$ and $(X,X\oplus S)$ are uniform, so $H(X\mid S)=H(X\mid X\oplus S)=\log2$, while $X=S\oplus(X\oplus S)$ is a function of both.

**Prefix omission**, $A_1=A_2=S$, $O_1=X\oplus S$:

- $I(X;O_1\mid A_1)=H(X\mid S)-0=\log2$;
- $I(X;A_2\mid A_1,O_1)=0$, because $A_2$ is a function of the prefix;
- $I(X;A_2\mid O_1)=H(X\mid X\oplus S)-0=\log2$.

**Coordinates.** An injective relabelling of $Y$ does not change the joint probabilities, so $H(X\mid f(Y))=H(X\mid Y)$ (`condEntropy_comp`). For $Y=(S,X\oplus S)$ and $f(a,b)=(a,a\oplus b)$, $f(Y)=(S,X)$. Both determine $X$, so both mutual informations are $H(X)=\log2$; but $H(X\mid Y_2)=\log2$ and $H(X\mid f(Y)_2)=H(X\mid X)=0$.
