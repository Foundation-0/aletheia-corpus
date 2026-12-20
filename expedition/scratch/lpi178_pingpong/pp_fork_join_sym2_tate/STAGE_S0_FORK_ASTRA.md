# Hodge-primitive graph lattices and the symmetric-square obstruction

## Decision

The positive quadratic argument transfers to **both** primitive lattices. Two distinctions are essential.

* For a graph, projection off an ample class $H$ alone has squared norm $(H\cdot\Gamma_\phi)^2/H^2>0$, even for the identity. The **additional** projection off the old primitive plane gives exactly $(4d-t^2)/2$. This is the squared distance measuring the rank jump.
* The scalar in $\operatorname{End}(V)$ belongs to $\wedge^2 V(1)$ in the tensor description. The normalized symmetric square is the **trace-zero** part. Every good local symmetric square has eigenvalue $1$, yet its eigenspaces need not have a common nonzero vector. Even a common fixed vector would leave critical zeros uncontrolled.

The exact finite conclusions below use intersection and degree identities as input. The geometric interpretation uses the usual Picard functor, duality for elliptic curves and complex uniformization in characteristic zero. The cohomological interpretation explicitly separates the external comparison theorems from the linear algebra. No assertion of a new Tate, analytic continuation, central nonvanishing or RH theorem is needed.

## 1. The geometric lattice and the new graph direction

### Theorem 1. Integral splitting

Work over an algebraic closure in characteristic zero, with an elliptic curve over a number field as the arithmetic case. Write $X=E_1\times E_2$, $F_1=\{0\}\times E_2$, $F_2=E_1\times\{0\}$ and $\Gamma_f=\{(x,f(x))\}$. Put $\deg 0=0$. Write $B$ for intersection, $Q(v)=B(v,v)$, and
$$
 W_f=\Gamma_f-(\deg f)F_1-F_2.
$$
Then, integrally,
$$
 \operatorname{NS}(X)=
 (\mathbb ZF_1\oplus\mathbb ZF_2)\ \perp\ W_{\operatorname{Hom}(E_1,E_2)},\qquad
 B(W_f,W_g)=-\big(\deg(f+g)-\deg f-\deg g\big).
$$
The fiber block is $\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$. In particular $\rho=2+\operatorname{rank}_{\mathbb Z}\operatorname{Hom}(E_1,E_2)$.

**Proof.** Remove the pullbacks of the restrictions of a line bundle to the axes. The remainder is trivial on both axes. Its restrictions to $\{x\}\times E_2$ have constant degree zero and give a pointed morphism $E_1\to\operatorname{Pic}^0(E_2)\simeq E_2$ using $P\mapsto[P]-[0]$. By rigidity it is a homomorphism. The normalized Poincaré bundle gives the inverse, with uniqueness by see-saw. Tensor product gives addition. The two pullbacks of degree-zero bundles account for $\operatorname{Pic}^0(X)$ by duality of products. Modulo them the two axis degrees give the fiber block. For the graph the two degrees to remove are $1$ on $F_1$ and $\deg f$ on $F_2$, and its normalized family gives $f$. Thus $f\mapsto W_f$ is additive and saturated. Every fiber or graph has square zero by translation. Distinct graphs intersect in the kernel of $f-g$, of length $\deg(f-g)$, also giving the correct square when $f=g$. Consequently $Q(W_f)=-2\deg f$ and polarization gives the claimed formula. This proves the splitting without inferring saturation from a nonzero determinant.

A nonzero homomorphism is an isogeny. If one exists, composition with its dual identifies $\operatorname{Hom}^0(E_1,E_2)$ with $\operatorname{End}^0(E_1)$ over $\mathbb Q$ since the two composites of an isogeny with its dual are multiplication by its degree. Thus nonisogenous factors have rank $2$, isogenous non-CM factors rank $3$, isogenous CM factors rank $4$. For a generator of degree $m$ in the rank-one Hom case the full determinant is $2m$. More generally, for $f\ne0$ of degree $m$, $g$ of degree $n$ and $r=\deg(f+g)-m-n$, the negative square of $W_g-rW_f/(2m)$ is $(4mn-r^2)/(2m)$. This follows by expansion. It vanishes precisely for rational dependence, since a nonzero integral Hom has positive degree and one can clear denominators. The four-class determinant in this case is $-(4mn-r^2)$.

### Theorem 2. Self-product, index and equality

Now set $E_1=E_2=E$, $\Delta=\Gamma_1$, $U=W_1=\Delta-F_1-F_2$, $W=W_\phi$, $d=\deg\phi$, $t=\operatorname{tr}\phi$ and $D=4d-t^2$. The trace convention is $\phi+\widehat\phi=[t]$. Then
$$
 \phi^2-[t]\phi+[d]=0,\qquad
 \deg(\phi-[m])=m^2-mt+d,\qquad \deg(2\phi-[t])=D .
$$
Indeed $\widehat\phi\phi=[d]$, and multiplying the conjugate factors gives the degree identity. Equivalently, over $\mathbb C$ write $E=\mathbb C/\Lambda$. A multiplier $\alpha$ preserving $\Lambda$ acts on the rank-two period lattice by an integral matrix with eigenvalues $\alpha,\bar\alpha$, trace $t$, determinant $d$. This also explains the scalar alternative. A real multiplier has scalar matrix and so is integral. A nonreal one generates an imaginary quadratic field, and every other multiplier commutes with its nonscalar rational matrix. The rational centralizer has dimension two since the image of one cyclic vector determines a commuting map. Hence the endomorphism ring is $\mathbb Z$ or a rank-two order with primitive element $1$ in its additive group.

In the ordered graph basis or generating list $F_1,F_2,\Delta,\Gamma_\phi$ the Gram matrix is
$$
 G_4=\begin{pmatrix}
 0&1&1&1\\1&0&1&d\\1&1&0&1+d-t\\1&d&1+d-t&0
 \end{pmatrix}.
$$
Its first three rows and columns give $G_3=J_3-I_3$ of eigenvalues $2,-1,-1$, determinant $2$. The integral triangular change to $F_1,F_2,U,W$ gives the fiber block and $-\left(\begin{smallmatrix}2&t\\t&2d\end{smallmatrix}\right)$. In coordinates $v=aF_1+bF_2+zU+wW$,
$$
 Q(v)=2ab-2z^2-2tzw-2dw^2,\qquad
 2Q(v)=4ab-(2z+tw)^2-Dw^2. \tag{1}
$$
Thus $\det G_4=-D$ and, for $D>0$, the signature is $(1,3)$. Omitting $W$ gives $(1,2)$ and the full non-CM lattice. The degree formula proves
$$
 D=0\iff 2\phi=[t]\iff \phi\in\mathbb Z.
$$
In the middle case $t^2=4d$ forces $t$ even and the Hom group is torsion free. For $\phi=[m]$, $\Gamma_{[m]}=m^2F_1+F_2+mU$. A redundant fourth coordinate in this case has to be eliminated before asserting positivity.

**Index qualification.** If the full order is $\mathbb Z+\mathbb Z\omega$ with $\omega^2-T\omega+N=0$ and $\phi=r+s\omega$, then
$$
 t=2r+sT,\quad d=r^2+rsT+s^2N,\quad D=s^2(4N-T^2).
$$
For $s\ne0$, the graph list spans index $|s|$ by additivity of $W$. Its determinant equals the full determinant exactly for $|s|=1$. For full CM formulas below always take an additive basis $1,\omega$. Otherwise the formulas apply to the indicated sublattice. For example $\phi=2i$ gives determinant $-16$ inside the Gaussian lattice of determinant $-4$.

## 2. The two saturated kernels

### Theorem 3. Exact primitive forms

Set $H_0=F_1+F_2$ and $H_1=F_1+F_2+\Delta=2F_1+2F_2+U$. Both are ample since the product polarization is ample and the diagonal is nef. Put $K_i=H_i^\perp\cap\operatorname{NS}$, $q=-Q$ on $K_i$. Let
$$
 A=F_1-F_2,\quad B_1=F_1+U,\quad B_2=F_2+U,\quad
 R=W-\tfrac t2 U,\quad g=\gcd(2,t),\quad \ell=2/g .
$$
In the table, $M=\left(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right)$ and $\langle u\rangle$ denotes a one-entry Gram block. Discriminants are positive determinants of the bilinear Gram matrices for $-B$.

| Lattice | $H$ | Integral basis of $K$ | Positive Gram | Discriminant | $[\operatorname{NS}:\mathbb ZH\oplus K]$ |
|---|---|---|---|---:|---:|
| rank 3 | $H_0$ | $A,U$ | $2I_2$ | $4$ | $2$ |
| rank 3 | $H_1$ | $B_1,B_2$ | $M$ | $3$ | $3$ |
| rank 4 | $H_0$ | $A,U,W$ | $\langle2\rangle\oplus\left(\begin{smallmatrix}2&t\\t&2d\end{smallmatrix}\right)$ | $2D$ | $2$ |
| rank 4 | $H_1$ | $B_1,B_2,\ell R$ | $M\oplus\langle\ell^2D/2\rangle$ | $3\ell^2D/2$ | $3\ell$ |

**Proof.** For $H_0$ the equation is $a+b=0$. Formula (1) gives
$$
 2q=4a^2+(2z+tw)^2+Dw^2. \tag{2}
$$
For $H_1$ the equation is $2(a+b-z)=tw$. Thus $\ell\mid w$, $z=a+b-tw/2$, and every choice of $a,b,w/\ell$ is allowed. This gives exactly the displayed basis and
$$
 2q=4(a^2+ab+b^2)+Dw^2=(2a+b)^2+3b^2+Dw^2. \tag{3}
$$
Set $w=0$ to obtain the rank-three arguments. Both identities prove strict positivity even over the real span when $D>0$. The integral forms are even by (1), with sharp minimum $2$ attained by $A$ or $B_1$. The positive Gram determinants follow directly. For an independent index check, $v\mapsto B(H,v)$ has image $\delta\mathbb Z$ and kernel $K$. The image of $H$ is $h=H^2$, so the index is $h/\delta$ and $\det(-B|_K)=|\det G|h/\delta^2$. Here $(h,\delta)$ equals $(2,1)$ for $H_0$, $(6,2)$ for rank-three $H_1$, and $(6,g)$ for rank-four $H_1$. In particular rational orthogonal splitting does not usually split the integral lattice.

| CM order discriminant | $(t,d)$ | $\det(-B\vert_{K_0})$ | $\det(-B\vert_{K_1})$ | $q(R)$ | $q(\ell R)$ |
|---:|---:|---:|---:|---:|---:|
| $-3$ | $(-1,1)$ | $6$ | $18$ | $3/2$ | $6$ |
| $-4$ | $(0,1)$ | $8$ | $6$ | $2$ | $2$ |
| $-7$ | $(1,2)$ | $14$ | $42$ | $7/2$ | $14$ |

For odd trace the old plane and integral residual line together have index two in $K_0$ because their $W$ coefficients are even. In $K_1$ the parity requirement already holds. This accounts for the factor of four in its determinant relative to using $R$ as though integral.

### Theorem 4. Exact residual and counterexample to the one-step claim

For $h=H^2$, $P_H v=v-B(H,v)H/h$ is rational, $hP_Hv$ is integral for integral $v$, and
$$
 h\,q(P_Hv)=B(H,v)^2-hQ(v).
$$
This follows by expansion. The right side vanishes precisely on $\mathbb QH$ by Theorem 3. On $v=\Gamma_\phi$ the two values of $q(P_Hv)$ are
$$
 \frac{(1+d)^2}{2},\qquad \frac{(2+2d-t)^2}{6}. \tag{4}
$$
Indeed the graph has square zero and the additional diagonal intersection is $\deg(1-\phi)$. For $\phi=1$ these are $2$ and $2/3$, while $D=0$. Even the primitive correspondence $W$ obtained by removing both fiber directions has $q(W)=2d$.

Let $L=\langle F_1,F_2,\Delta\rangle_{\mathbb Q}$. The new component is the same for either polarization:
$$
 \Gamma_\phi=\underbrace{dF_1+F_2+\tfrac t2 U}_{v_{\rm old}\in L}+R,\qquad
 R\perp L,\qquad
 P_H\Gamma_\phi=P_Hv_{\rm old}+R.
$$
Indeed $B(W,U)=-t$, $Q(U)=-2$. Since $L=\mathbb QH\perp(L\cap H^\perp)$, removing $L\cap H^\perp$ after $H$ gives $R$ exactly. In particular
$$
 q(R)=2d-\tfrac{t^2}2=\tfrac D2,\quad
 q(2W-tU)=2D,\qquad
 q(P_H\Gamma_\phi)=q(P_Hv_{\rm old})+\tfrac D2.
$$
The old terms are $((d-1)^2+t^2)/2$ and $(2+2d-t)^2/6-D/2$, respectively. Equivalently $D=q(U)q(W)-(-B(U,W))^2$ is the Cauchy–Schwarz gap on the correspondence plane. Its vanishing criterion is Theorem 2. The residual is also $\tfrac12 W_{2\phi-[t]}$. A scalar graph can lie in a CM lattice, so the jump is equivalent to **existence** of a positive gap, not positivity for every nonzero graph. In a full basis the integral generator of $L^\perp$ is $\ell R$ by the coefficient of $U$.

## 3. Exact scope of the quadratic transfer

### Theorem 5. Square completion, scaling and conditional injectivity

Take either $K_i$ and extend $q$ to its rational span. For $h,u>0$, $k\in\mathbb Z$ and $z,v$ in the span,
$$
 (1+hu)\big(q(z)/u+hq(z+kv)\big)
 =hk^2q(v)+q((1+hu)z+hukv)/u. \tag{5}
$$
Here $h$ is a cost parameter. Expand by bilinearity and collect the three coefficients of $q(z),-B(z,v),q(v)$. The last term is nonnegative with equality precisely at $z=-hukv/(1+hu)$. This gives the exact rational minimum for rational parameters, and a lower bound for integral witnesses where this minimizer may be unavailable. Multiplying (5) by $u$ clears the displayed division. Independently $q(kv)=k^2q(v)$, hence $kv=0$, $k\ne0$ implies $v=0$. More strongly $q(kv)\ge 2k^2$ for nonzero integral $v$, with equality attainable. The ambient intersection form fails the positivity test already on $F_1\ne0$ of square zero.

**Transfer with an external relation map.** Let $M$ be a torsion-free abelian group, $P:M\to A'$ additive, $T:M\to K_i\otimes\mathbb Q$ additive and $C:M\to\mathbb Q$ a budget. Assume $q(Tv)>C(v)$ for every $v\ne0$. Require for every $v\in\ker P$ and rational $\epsilon>0$ some integer $k\ge1$, positive rational $h,u$ and $z$ such that
$$
 (1+hu)\big(q(z)/u+hq(z+kTv)\big)\le hk^2(C(v)+\epsilon).
$$
Then $P$ is injective even modulo target torsion. Indeed (5) bounds $hk^2q(Tv)$ by the right side. Choosing $\epsilon=(q(Tv)-C(v))/2$ contradicts this for a nonzero relation. If $P(v)$ is torsion then $nv\in\ker P$ for some $n>0$, hence $nv=0$ and $v=0$. An additive error bounded independently of $k$ in a bound with fixed $h,u$ and arbitrarily large $k$ suffices by the same argument. At equality $C(v)=q(Tv)$, take $P=0$ on $M=K_i$, $T$ the inclusion and use the minimizer. All witnesses exist and the claimed injectivity fails. Thus a strict gap and a genuine relation witness matter. Positivity alone proves torsion freeness of the source, with no control over an unrelated target.

The squeeze also has an exact realization. On $K_i$ write $v=v_0+wR$ with $v_0\in L\cap H_i^\perp$. Then
$$
 0\le q(v_0)\le q(v)=q(v_0)+Dw^2/2 .
$$
Any further upper bound $q(v)\le c(v)$ needs its own input. No fixed finite cap works on all multiples of a nonzero vector.

### Theorem 6. Sharp missing-direction threshold

Use an independent positive semidefinite operator on the real primitive space with its positive metric. Write $n=\rho-1$, $c>0$ for the reference scalar and $\lambda_j$ for its eigenvalues, including at least $k$ zeros. Define
$$
 F=(\textstyle\sum_j\lambda_j-nc)^2+2\sum_j(\lambda_j-c)^2.
$$
Then
$$
 F\ge \frac{2kc^2(n+2)}{n-k+2}.
$$
Reserve $k$ zeros, put $s=n-k$, $x_j=\lambda_j-c$ on the remaining positions and $A'=\sum_j x_j-kc$. Expanding the ordered double sum proves
$$
 (s+2)F-2kc^2(n+2)
 =\sum_j(2x_j+A')^2+\sum_{i,j}(x_i-x_j)^2 .
$$
Every retained eigenvalue equal to $c(n+2)/(s+2)$ achieves equality and is necessary when $s>0$. For $s=0$ the sums are empty. A scaled orthogonal projection realizes the sharp constant on either primitive metric. The coefficients of $c^2$ are

| $n$ | $k=1$ | $k=2$ | $k=3$ |
|---:|---:|---:|---:|
| 2 | $8/3$ | $8$ | — |
| 3 | $5/2$ | $20/3$ | $15$ |

In a CM primitive space the old plane has codimension one. A sample operator supported there costs at least $5c^2/2$, attained by $5c/4$ times the old-plane projection. The discriminant controls lattice volume and the graph residual. The universal threshold depends only on dimension, defect and reference scalar. It is a lower bound on a specified trace-retaining loss. A scalar Frobenius trace can be negative and supplies neither this operator nor an upper estimate on its loss.

## 4. The obstruction at the Tate point and the center

### Theorem 7. Identifying the summands

Let $V=H^1_{\rm et}(E_{\bar K},\mathbb Q_\ell)$ over a number field $K$, with geometric Frobenius convention, so $\det V=\mathbb Q_\ell(-1)$. The Künneth and cup product identifications give
$$
 H^2_{\rm et}((E^2)_{\bar K},\mathbb Q_\ell)(1)
 \simeq {\bf1}^{\oplus2}\oplus(V\otimes V)(1)
 \simeq {\bf1}^{\oplus3}\oplus\operatorname{Sym}^2 V(1).
$$
Indeed $V^\vee\simeq V\otimes(\det V)^{-1}$. Under $V\otimes V^\vee=\operatorname{End}(V)$ the alternating line acts by scalars and symmetric tensors have trace zero, since contraction against an alternating form kills them. The two exterior cohomology classes of the factors and the scalar correspondence give the three old lines. Under the correspondence identification the trace subtraction $\phi-(t/2)1$ is exactly the operation defining $R$, up to the choice of dual action on cohomology.

The arithmetic equality $\operatorname{End}_{G_K}(V)\simeq\operatorname{End}_K^0(E)\otimes\mathbb Q_\ell$ (up to opposite algebra) uses the isogeny theorem for number fields as an additional input. With it the invariant dimension of the full twisted $H^2$ is $2+\operatorname{rank}\operatorname{End}_K(E)$. Geometric rank uses a field of definition of all endomorphisms. In the CM case Galois acts on the order by identity or conjugation. The trace-zero line changes sign under conjugation. Thus for a CM curve over $\mathbb Q$ the fourth geometric class contributes a quadratic character over $\mathbb Q$ and becomes trivial over its CM field. In particular geometric rank four does not imply four rational Tate classes over $\mathbb Q$. Over the CM field the two character lines of $V$ give a split symmetric square with a trivial middle character after twisting. Over $\mathbb Q$ the trace-zero CM line and its two-dimensional complement still give a reducible representation.

### Proposition 8. Local fixed lines versus simultaneous invariants

At a good prime over $\mathbb Q$ write $\alpha+\beta=a_p$, $\alpha\beta=p$. The symmetric-square trace is $\alpha^2+\alpha\beta+\beta^2=a_p^2-p=b_p$. With $x=b_p/p$ and $Z=p^{-s}$ in unitary normalization the reciprocal local polynomial is
$$
 P_p(Z)=(1-Z)(1-(x-1)Z+Z^2)=1-xZ+xZ^2-Z^3.
$$
Its three eigenvalues are $\alpha/\beta,1,\beta/\alpha$. The Weil bound gives $-1\le x\le3$ and the upper endpoint is impossible for prime $p$ by integrality. For the Frobenius endomorphism of the **reduction** the graph calculation gives
$$
 D_p=4p-a_p^2=p(3-x),\qquad q(R_p)=D_p/2.
$$
The degree and graph calculation applies to this endomorphism even if the reduction has other endomorphisms. Strict positivity holds at every good prime, including for non-CM curves. A special-fiber graph need not lift. At $p=19$ the models $y^2+y=x^3-x$ and $y^2=x^3-x$ both have $20$ points, $a_p=0$, $x=-1$, $P_p=(1-Z)(1+Z)^2$ and $q(R_p)=38$, despite different geometric ranks in characteristic zero.

**Minimal logical failure.** For each Frobenius there exists a fixed line. A Tate class requires one vector fixed simultaneously. Even two rotations suffice to break the inference. In dimension three take $\operatorname{diag}(1,-1,-1)$ and $\operatorname{diag}(-1,1,-1)$. Every element of their group has eigenvalue $1$, but the two fixed axes intersect in zero. These are actual conjugation actions on trace-zero $2\times2$ matrices, using conjugation by $\operatorname{diag}(1,-1)$ and the coordinate swap in the basis consisting of the diagonal difference, symmetric swap and skew swap. This is an exact obstruction inside the adjoint pattern. In particular extracting $(1-Z)$ prime by prime does not force a global pole.

**Normalization and analytic gap.** Write $L_u(s)=L_{\rm mot}(\operatorname{Sym}^2 E,s+1)$. The unitary boundary $1$ corresponds to motivic $2$ and the center $1/2$ to motivic $3/2$. Away from bad factors the tensor decomposition gives
$$
 L_u(V\otimes V,s)=\zeta^{\rm good}(s)L_u(s),\qquad
 L(H^2(E^2)(1),s)^{\rm good}=\zeta^{\rm good}(s)^3 L_u(s)
$$
with all products restricted to the same good primes. Here the left tensor product is normalized by dividing its Frobenius eigenvalues by $p$. Thus the always-trivial endomorphism contributes at $1$ through the **tensor product**. Attributing it to the symmetric square alone is incorrect. A genuine trivial summand supplies a zeta factor. Converting factors into exact pole orders additionally requires control of the complementary factor there. For example a primewise extraction from the symmetric square leaves first coefficient $x-1$, of model mean $-1$ over $\mathbb Q$, so possible cancellation cannot be discarded. An analytic order is a property of the continued global function. Local polynomials have the same coefficients at both arguments. Neither the primitive metric nor the fixed-space calculation supplies continuation, central vanishing order or zero exclusion throughout the critical strip.

The local skewness also rules out a universal trace sign flip within this family. At $p=3$ the $37$ model has $a_p=-3$, $x=2$ and $-2$ lies outside the allowed range. Replacing $a_p$ by $-a_p$ leaves $x$ unchanged. This defeats an argument requiring exact reflection of the normalized trace. It gives no general impossibility theorem for analytic positivity methods.

### Proposition 9. Exact moment check

Let $Y=2\cos\theta$, $x=Y^2-1$. Under the non-CM model with density $2\sin^2\theta/\pi$ on $[0,\pi]$, the even moments of $Y$ are $\binom{2j}{j}/(j+1)$. For a uniform circle the corresponding moments are $\binom{2j}{j}$ by constant-term extraction in $(z+z^{-1})^{2j}$. Multiplication by $2-Y^2/2$ gives the first formula from the second. Expand $(Y^2-1)^r$ by the binomial theorem. For CM over $\mathbb Q$ mix the uniform-circle moments of $x$ equally with the atom $x=-1$.

| Law | $m_0$ | $m_1$ | $m_2$ | $m_3$ | $m_4$ |
|---|---:|---:|---:|---:|---:|
| Non-CM | 1 | 0 | 1 | 1 | 3 |
| Circle component | 1 | 1 | 3 | 7 | 19 |
| Inert atom | 1 | $-1$ | 1 | $-1$ | 1 |
| CM mixture | 1 | 0 | 2 | **3** | **10** |

In particular the proposed CM pair $(2,7)$ for $(m_3,m_4)$ contradicts the specified mixture. The correct pair is $((7-1)/2,(19+1)/2)$. These are exact integrals of model laws. Identifying them with limiting prime averages requires equidistribution. No finite prime range is required to reproduce them exactly. Even with the prescribed support, equal masses at $\pm1$ match the non-CM first two moments while giving $m_3=0$ and $m_4=1$. This illustrates the loss in using only second moments independently of the simultaneous-invariants obstruction.

## 5. Reproduction and formalization boundary

The independent checker is [work/ns_hodge_primitive_exact.py](work/ns_hodge_primitive_exact.py). Run from the directory containing this memo.

```sh
python3 -I -B work/ns_hodge_primitive_exact.py
python3 -I -O -B work/ns_hodge_primitive_exact.py
python3 -I -B -W error work/ns_hodge_primitive_exact.py
```

All three runs passed with byte-for-byte comparison of standard output. Each produced 29,936 bytes with SHA-256 `309764c01a3f71b15c3d35f169146fc55345b7209f146b480275a7d1b099f7d9`. Source SHA-256 is `63c7423491b4bcd745842265470b3baddff1f7b092f7b2a28e993a59a467cc98`. The code uses integers and `Fraction`, explicit exceptions and no bare assertions. The checks cover the base lattice, all 335 positive-discriminant pairs with $0\le d\le25$, $t^2<4d$, and the scalar boundary through $|m|=5$. They recompute determinants, indices, projections, primitive basis coordinates on the box $[-2,2]^\rho$, scaling, selected costs and equality spectra, and the model moments. The finite tests supplement the proofs.

For the seven explicit equations the checker counts points at every good prime through $500$. Coefficients below mean $y^2+a_1xy+a_3y=x^3+a_2x^2+a_4x+a_6$. Labels identify families and the equations specify the exact models tested. For $27$ the substitution $(X,Y)=(4x,8y+4)$ gives $Y^2=X^3-432$ away from $2$ and the integral equation in the table handles $2$. For $32$ the requested $y^2=x^3-x$ is used. No independent catalogue numbering check is assumed.

| Family | $(a_1,a_2,a_3,a_4,a_6)$ | Good primes | $a_p=0$ | $\lfloor1000(\widehat m_1,\widehat m_2,\widehat m_3,\widehat m_4)\rfloor$ componentwise |
|---|---|---:|---:|---|
| 11a | $(0,-1,1,-10,-20)$ | 94 | 3 | $(-74,829,669,2200)$ |
| 14a | $(1,0,1,4,-6)$ | 93 | 6 | $(-69,737,412,1409)$ |
| 37a | $(0,0,1,-1,0)$ | 94 | 4 | $(-93,902,674,2388)$ |
| 389a | $(0,1,1,-2,0)$ | 94 | 1 | $(-7,804,704,2184)$ |
| 27a | $(0,0,1,0,-7)$ | 94 | 49 | $(-126,1684,1976,7044)$ |
| 32a | $(0,0,0,-1,0)$ | 94 | 50 | $(-116,1789,2232,7807)$ |
| 49a | $(1,-1,0,-2,-1)$ | 94 | 48 | $(-89,1775,2265,7812)$ |

For odd $p$ count square roots of $(a_1x+a_3)^2+4(x^3+a_2x^2+a_4x+a_6)$ for each $x$, add the point at infinity, then subtract from $p+1$. At $2$ enumerate directly. The output contains every $(p,a_p,b_p)$ and each exact rational sample moment $\widehat m_r=\sum_p x_p^r/\#\{p\}$. The determinant of $pI-Z\operatorname{Sym}^2\left(\begin{smallmatrix}0&-p\\1&a_p\end{smallmatrix}\right)$ is compared with $p^3P_p(Z)$ at four distinct integer arguments, enough for cubics. The verifier also checks inert odd primes for the stated CM discriminants, the Weil interval and the graph determinant. These computations do not certify CM classifications from finite samples.

### Suggested pure-Init theorem interfaces

1. Use integer coordinates with $2Q$ as in (1). State the kernel hypotheses $a+b=0$ or $2(a+b-z)=tw$ and prove (2), (3) by expansion. Split the rank-three version out by $w=0$. Derive strictness from vanishing of squares and $D>0$. For $D=0$ retain only three independent coordinates.
2. Encode $2R=2W-tU$ and $hP_Hv=hv-B(H,v)H$ as integral vectors. Prove orthogonality, $-Q(2R)=2D$ and $-Q(hP_Hv)=h(B(H,v)^2-hQ(v))$ separately. For saturation use the even and odd trace cases. A generic arithmetic certificate for $t^2=4d$ only yields $t=2m,d=m^2$. Identifying an actual scalar endomorphism uses the degree-zero criterion.
3. Prove integral $k^2$ scaling and the cleared version of (5). For a rational witness clear common positive denominators first. Carry strict gaps and cost witnesses as hypotheses. State the finite spectral identity with a padded list or explicit coordinates for dimensions two and three. Use the ordered double sum, or twice the unordered sum.
4. Keep the graph Gram data, Frobenius polynomial identities and counterexamples separate from geometric comparison, equidistribution and analytic hypotheses. The reference report's cost-witness passage and section 7.3 supply the abstract templates. Neither provides those extra hypotheses.

This blinded stage supplies the mathematical memo and exact verifier. Lean implementation, kernel replay, staging and commits belong to the final formalization stage. No staging tree changes were made.
