# Hodge-primitive graph lattices and the symmetric-square obstruction

## Decision

The positive quadratic argument transfers to **both** primitive lattices. Two distinctions are essential.

* For a graph, projection off an ample class $H$ alone has squared norm $(H\cdot\Gamma_\phi)^2/H^2>0$, even for the identity. The **additional** projection off the old primitive plane gives exactly $(4d-t^2)/2$. This is the squared distance measuring the rank jump.
* The scalar in $\operatorname{End}(V)$ belongs to $\wedge^2 V(1)$ in the tensor description. The normalized symmetric square is the **trace-zero** part. Every good local symmetric square has eigenvalue $1$, yet its eigenspaces need not have a common nonzero vector. Even a common vector would give a Tate summand, not a theorem about critical zeros.

The exact finite conclusions below use intersection and degree identities as input. The geometric interpretation uses the usual Picard functor, duality for elliptic curves and complex uniformization in characteristic zero. The cohomological interpretation explicitly separates the external comparison theorems from the linear algebra. No assertion of a new Tate, analytic continuation, central nonvanishing or RH theorem is needed.

## 1. The geometric lattice and the new graph direction

### Theorem 1. Integral splitting

Work over an algebraic closure in characteristic zero, with an elliptic curve over a number field as the arithmetic case. Write $X=E_1\times E_2$, $F_1=\{0\}\times E_2$, $F_2=E_1\times\{0\}$ and $\Gamma_f=\{(x,f(x))\}$. Put $\deg 0=0$. Write $B$ for intersection, $Q(v)=B(v,v)$, and
\[
 W_f=\Gamma_f-(\deg f)F_1-F_2.
\]
Then, integrally,
\[
 \operatorname{NS}(X)=
 (\mathbb ZF_1\oplus\mathbb ZF_2)\ \perp\ W_{\operatorname{Hom}(E_1,E_2)},\qquad
 B(W_f,W_g)=-\big(\deg(f+g)-\deg f-\deg g\big).
\]
The fiber block is $\left(\begin{smallmatrix}0&1\\1&0\end{smallmatrix}\right)$. In particular $\rho=2+\operatorname{rank}_{\mathbb Z}\operatorname{Hom}(E_1,E_2)$.

**Proof.** Remove the pullbacks of the restrictions of a line bundle to the axes. The remainder is trivial on both axes. Its restrictions to $\{x\}\times E_2$ have constant degree zero and give a pointed morphism $E_1\to\operatorname{Pic}^0(E_2)\simeq E_2$ using $P\mapsto[P]-[0]$. By rigidity it is a homomorphism. The normalized Poincaré bundle gives the inverse, with uniqueness by see-saw. Tensor product gives addition. The two pullbacks of degree-zero bundles account for $\operatorname{Pic}^0(X)$ by duality of products. Modulo them the two axis degrees give the fiber block. For the graph the two degrees to remove are $1$ on $F_1$ and $\deg f$ on $F_2$, and its normalized family gives $f$. Thus $f\mapsto W_f$ is additive and saturated. Every fiber or graph has square zero by translation. Distinct graphs intersect in the kernel of $f-g$, of length $\deg(f-g)$, also giving the correct square when $f=g$. Consequently $Q(W_f)=-2\deg f$ and polarization gives the claimed formula. This proves the splitting without inferring saturation from a nonzero determinant.

A nonzero homomorphism is an isogeny. If one exists, composition with its dual identifies $\operatorname{Hom}^0(E_1,E_2)$ with $\operatorname{End}^0(E_1)$ over $\mathbb Q$ since the two composites of an isogeny with its dual are multiplication by its degree. Thus nonisogenous factors have rank $2$, isogenous non-CM factors rank $3$, isogenous CM factors rank $4$. For a generator of degree $m$ in the rank-one Hom case the full determinant is $2m$. More generally, for $f\ne0$ of degree $m$, $g$ of degree $n$ and $r=\deg(f+g)-m-n$, the negative square of $W_g-rW_f/(2m)$ is $(4mn-r^2)/(2m)$. This follows by expansion. It vanishes precisely for rational dependence, since a nonzero integral Hom has positive degree and one can clear denominators. The four-class determinant in this case is $-(4mn-r^2)$.

### Theorem 2. Self-product, index and equality

Now set $E_1=E_2=E$, $\Delta=\Gamma_1$, $U=W_1=\Delta-F_1-F_2$, $W=W_\phi$, $d=\deg\phi$, $t=\operatorname{tr}\phi$ and $D=4d-t^2$. The trace convention is $\phi+\widehat\phi=[t]$. Then
\[
 \phi^2-[t]\phi+[d]=0,\qquad
 \deg(\phi-[m])=m^2-mt+d,\qquad \deg(2\phi-[t])=D .
\]
Indeed $\widehat\phi\phi=[d]$, and multiplying the conjugate factors gives the degree identity. Equivalently, over $\mathbb C$ write $E=\mathbb C/\Lambda$. A multiplier $\alpha$ preserving $\Lambda$ acts on the rank-two period lattice by an integral matrix with eigenvalues $\alpha,\bar\alpha$, trace $t$, determinant $d$. This also explains the scalar alternative. A real multiplier has scalar matrix and so is integral. A nonreal one generates an imaginary quadratic field, and every other multiplier commutes with its nonscalar rational matrix. The rational centralizer has dimension two since the image of one cyclic vector determines a commuting map. Hence the endomorphism ring is $\mathbb Z$ or a rank-two order with primitive element $1$ in its additive group.

In the ordered graph basis or generating list $F_1,F_2,\Delta,\Gamma_\phi$ the Gram matrix is
\[
 G_4=\begin{pmatrix}
 0&1&1&1\\1&0&1&d\\1&1&0&1+d-t\\1&d&1+d-t&0
 \end{pmatrix}.
\]
Its first three rows and columns give $G_3=J_3-I_3$ of eigenvalues $2,-1,-1$, determinant $2$. The integral triangular change to $F_1,F_2,U,W$ gives the fiber block and $-\left(\begin{smallmatrix}2&t\\t&2d\end{smallmatrix}\right)$. In coordinates $v=aF_1+bF_2+zU+wW$,
\[
 Q(v)=2ab-2z^2-2tzw-2dw^2,\qquad
 2Q(v)=4ab-(2z+tw)^2-Dw^2. \tag{1}
\]
Thus $\det G_4=-D$ and, for $D>0$, the signature is $(1,3)$. Omitting $W$ gives $(1,2)$ and the full non-CM lattice. The degree formula proves
\[
 D=0\iff 2\phi=[t]\iff \phi\in\mathbb Z.
\]
In the middle case $t^2=4d$ forces $t$ even and the Hom group is torsion free. For $\phi=[m]$, $\Gamma_{[m]}=m^2F_1+F_2+mU$. A redundant fourth coordinate in this case has to be eliminated before asserting positivity.

**Index qualification.** If the full order is $\mathbb Z+\mathbb Z\omega$ with $\omega^2-T\omega+N=0$ and $\phi=r+s\omega$, then
\[
 t=2r+sT,\quad d=r^2+rsT+s^2N,\quad D=s^2(4N-T^2).
\]
For $s\ne0$, the graph list spans index $|s|$ by additivity of $W$. Its determinant equals the full determinant exactly for $|s|=1$. For full CM formulas below always take an additive basis $1,\omega$. Otherwise the formulas apply to the indicated sublattice. For example $\phi=2i$ gives determinant $-16$ inside the Gaussian lattice of determinant $-4$.

## 2. The two saturated kernels

### Theorem 3. Exact primitive forms

Set $H_0=F_1+F_2$ and $H_1=F_1+F_2+\Delta=2F_1+2F_2+U$. Both are ample since the product polarization is ample and the diagonal is nef. Put $K_i=H_i^\perp\cap\operatorname{NS}$, $q=-Q$ on $K_i$. Let
\[
 A=F_1-F_2,\quad B_1=F_1+U,\quad B_2=F_2+U,\quad
 R=W-\tfrac t2 U,\quad g=\gcd(2,t),\quad \ell=2/g .
\]
In the table, $M=\left(\begin{smallmatrix}2&1\\1&2\end{smallmatrix}\right)$ and $\langle u\rangle$ denotes a one-entry Gram block. Discriminants are positive determinants of the bilinear Gram matrices for $-B$.

| Lattice | $H$ | Integral basis of $K$ | Positive Gram | Discriminant | $[\operatorname{NS}:\mathbb ZH\oplus K]$ |
|---|---|---|---|---:|---:|
| rank 3 | $H_0$ | $A,U$ | $2I_2$ | $4$ | $2$ |
| rank 3 | $H_1$ | $B_1,B_2$ | $M$ | $3$ | $3$ |
| rank 4 | $H_0$ | $A,U,W$ | $\langle2\rangle\oplus\left(\begin{smallmatrix}2&t\\t&2d\end{smallmatrix}\right)$ | $2D$ | $2$ |
| rank 4 | $H_1$ | $B_1,B_2,\ell R$ | $M\oplus\langle\ell^2D/2\rangle$ | $3\ell^2D/2$ | $3\ell$ |

**Proof.** For $H_0$ the equation is $a+b=0$. Formula (1) gives
\[
 2q=4a^2+(2z+tw)^2+Dw^2. \tag{2}
\]
For $H_1$ the equation is $2(a+b-z)=tw$. Thus $\ell\mid w$, $z=a+b-tw/2$, and every choice of $a,b,w/\ell$ is allowed. This gives exactly the displayed basis and
\[
 2q=4(a^2+ab+b^2)+Dw^2=(2a+b)^2+3b^2+Dw^2. \tag{3}
\]
Set $w=0$ to obtain the rank-three arguments. Both identities prove strict positivity even over the real span when $D>0$. The integral forms are even by (1), with sharp minimum $2$ attained by $A$ or $B_1$. The positive Gram determinants follow directly. For an independent index check, $v\mapsto B(H,v)$ has image $\delta\mathbb Z$ and kernel $K$. The image of $H$ is $h=H^2$, so the index is $h/\delta$ and $\det(-B|_K)=|\det G|h/\delta^2$. Here $(h,\delta)$ equals $(2,1)$ for $H_0$, $(6,2)$ for rank-three $H_1$, and $(6,g)$ for rank-four $H_1$. In particular rational orthogonal splitting does not usually split the integral lattice.

| CM order discriminant | $(t,d)$ | $\det(-B|_{K_0})$ | $\det(-B|_{K_1})$ | $q(R)$ | $q(\ell R)$ |
|---:|---:|---:|---:|---:|---:|
| $-3$ | $(-1,1)$ | $6$ | $18$ | $3/2$ | $6$ |
| $-4$ | $(0,1)$ | $8$ | $6$ | $2$ | $2$ |
| $-7$ | $(1,2)$ | $14$ | $42$ | $7/2$ | $14$ |

For odd trace the old plane and integral residual line together have index two in $K_0$ because their $W$ coefficients are even. In $K_1$ the parity requirement already holds. This accounts for the factor of four in its determinant relative to using $R$ as though integral.
