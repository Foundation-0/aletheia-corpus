# LPI-505 · Ring N3 | What equality at 58 would cost

**Phase 1 · mathematical discovery · 1 January 2027**

**Main finding.** Under the hypotheses of [Rudd, *Fano Surfaces*, Theorem 15.1](https://github.com/tavisrudd/sym5-fano-selmer), I obtain the following test over the **degree-30** line field $K$. Write $A=E^{(29)}$ for the quadratic twist, and use ordinary elliptic Selmer groups in the premise.

$$
\boxed{\quad \dim_{\mathbf F_7}\operatorname{Sel}_7(A/K)\ne10
\quad\Longrightarrow\quad n_5+n_3\le57.\quad} \tag{A}
$$

There is a second test at 3. Equality at 58 forces the new 3-primary Tate–Shafarevich group of $A$ over the degree-210 field to be elementary of dimension **24 or 36**, and that of its specified 3-isogenous quotient to vanish. The proof retains the cost of restriction at 7 and removes the constant Fourier modes on the real elliptic circles. Both operations matter at this precision. I have **not** determined the premise of (A) or excluded the exceptional cases. The numerical ceiling for the curve remains 58 **conditionally**.

Independently, the local duality constraints admit equality, even with two independent finite quintic localizations. I give a new test using the last two inverse logarithm coefficients. On the physics side, boundary count fails even at fixed code dimension. A qutrit example has an exact diagonal path barrier $8/27$.

**Status key.** `VERIFIED_EXACT` records finite calculations or direct deductions. `NEW_LEMMA_CANDIDATE` marks a derivation offered for review, with its hypotheses and proof. No priority claim is intended. `STRUCTURAL_OBSTRUCTION` states the scope of an impossibility result. `OPEN_FRONTIER` identifies missing arithmetic or analytical input.

## 1. Which inequality is at stake?

The [cached Fano manuscript](raw_t0/n3/tavisrudd_sym5_fano_selmer.txt) §§7–8, 10, 13–15 and the [adjacent paper](raw_t0/n3/tavisrudd_adjacent_odd_descent.txt) §§1–5 use
$$
T_j=\operatorname{Sym}^jT_{29}(E)((1-j)/2),\quad M_j=T_j/29,\quad
n_j=\dim_{\mathbf F_{29}}\operatorname{Sel}_f(M_j).
$$
Here the residual local conditions are reductions of the integral inverse images of rational Bloch–Kato finite conditions. Write $r$ for the rational quintic Selmer rank. Local vanishing of residual invariants at 2, 11 and 29, the good unramified conditions elsewhere and the global invariant vanishing identify $n_5$ with the discrete Selmer 29-torsion dimension (Fano §8.5). The difference $n_5-r$ is even by Fano Proposition 8.6. That gives no parity of $r$ by itself.

| Input from Rudd | Consequence being used |
|---|---|
| Fano Theorems 7.5 and 8.1, computer-assisted | $2\le r\le n_5\le179$. The cited Dedekind zero input gives 174. |
| Fano Corollary 13.4, no analytic estimate | $n_5+n_3\le2+\dim Y^+$. |
| Fano Theorem 14.1 | $n_5+n_3\le69$ with its BSD, continuation and two signed test assumptions. |
| **Hypothesis H** throughout §§2–3 below | Fano Theorem 15.1 assumes **P** for the six nontrivial projectors (entire, order at most one, functional equation and central-line zeros), number-field BSD including finiteness and the leading-term formula for the isogeny class over $K,F$, and the equivariant order formula. These give $m\le10$ even, $\dim Y^+\le56$ and $n_5+n_3\le58$. |

The interval of width 56 concerns a residual dimension. The [*Two Hard Problems, One Fool?* guide](raw_t0/n3/tavisrudd_guide.txt), especially lines 1059–1170, describes the underlying rank question. Neither the analytic double zero nor rank two at 5 and 7 supplies the missing upper bound at 29.

Fix a line in $E[29]$. Its stabilizer field $K$ has degree 30. Write $\delta$ for line character divided by quotient character. Then $F/K$ is the unramified cyclic extension of degree seven cut out by $\chi=\delta^{16}$, and $Y^\pm=\operatorname{Sel}_{29}(A/F)^{\chi^{\pm1}}$, with $\chi^{-1}=\delta^{12}$. In §§2–3 set
$$
E'\colon y^2=x^3-x^2+3x+1,\quad A'=(E')^{(29)},\quad
G=\operatorname{Gal}(F/K),\quad
6m=r_F-r_K,\quad d=3m.
$$
The $r_L$ here are elliptic ranks of $A$ or $A'$ over $L$. The quotient $\phi:A\to A'$ has degree three (Fano §15.3). It preserves all 7- and 29-primary groups in use. Put $s=v_{29}(\#\operatorname{Sha}_F/\#\operatorname{Sha}_K)$ for either curve. Here and below $\operatorname{Sha}$ denotes the usual elliptic Tate–Shafarevich group unless given a BK superscript. Its new part for a prime different from 7 is the kernel of the averaging idempotent on the primary group over $F$. Restriction identifies the complementary part with the group over $K$. The Kummer sequence and Cassels–Tate pairing between inverse characters give
$$
n_5+n_3\le 2+\dim Y^+\le 2+m+s/2. \tag{1}
$$

## 2. NEW_LEMMA_CANDIDATE · A second Selmer group limits the first

### 2.1 Retain the 7-primary price of restriction

This part works for either elliptic curve $B=A,A'$. Set $\Lambda=B(F)/B(F)_{\rm tors}$, $U=\Lambda^G$, $N=\ker(\operatorname{Norm}:\Lambda\to\Lambda)$ and $7^j=[\Lambda:U+N]$. Rudd's Proposition 11.2 shows $j\le\min(r_K,m)$. In fact $U$ is the lattice over $K$, the norm identifies the index with $[\operatorname{Norm}\Lambda:7U]$, and for a generator $\sigma$ of $G$,
$$
|H^1(G,B(F))|=[N:(\sigma-1)\Lambda]=7^{m-j}.
$$
Here torsion has order prime to seven by reduction at 29 and absence of 29-torsion. The determinant of $\sigma-1$ on $N$ has absolute value $7^m$.

Let $C=\operatorname{Sha}(B/K)[7^\infty]$, $D=\operatorname{Sha}(B/F)[7^\infty]$, $f:C\to D$ restriction, and
$$
a=\dim C[7],\quad k=\log_7\lvert\ker f\rvert,\quad b=\log_7|\operatorname{coker} f|,
\quad u=\dim_{\mathbf F_7}\operatorname{Sel}_7(B/K)=r_K+a .
$$
The restricted Cassels–Tate pairing on $f(C)$ pulls back to **seven times** the pairing on $C$, by corestriction adjointness, equivalently by summing local invariants after base change. Use the principal polarization and finiteness. Thus
$$
k\le\min(a,m-j),\qquad
\operatorname{rad}(f(C))=f(C[7]),\qquad b\ge a-k.
$$
Indeed the radical lies in $f(C)^\perp$, of order $7^b$ by perfect duality on $D$. The kernel bounds follow by corestriction and inflation–restriction. There is no 7-torsion correction in $u$.

In Rudd's height normalization the regulator ratio is $7^{r_K-2j}\operatorname{Reg}(N)$. Relative to his lower bound $7^{-m}$ for the combined index and 7-primary factors, the **exact extra exponent** is
$$
e=m+r_K-2j+b-k\ \ge\ \lvert u-m\rvert . \tag{2}
$$
For the lower bound $u-m$ insert $b\ge a-k,\ k\le m-j$. For $m-u$ insert $b\ge0,\ k\le a,\ j\le r_K$.

Under H this exponent is **even**. The two finite Sha orders are squares by the alternating perfect pairing. Also $r_K$ is even. To see the latter directly, divide the BSD formulas for $A'$ and $A$ over $K$. By §15.3 the period ratio is $3^{14}$, the component products agree and the regulator ratio is $3^{r_K}$ divided by the square of the isogeny index. Torsion enters by squares. Equal $L$-functions imply even $r_K$ by the 3-adic valuation. The order $m$ is even by §15.1.

Equality $e=0$ is especially restrictive. Decompose it as
$$
e=(r_K-j)+(m-j-k)+b .
$$
All terms are nonnegative. Hence $j=r_K$, $b=0$, $k=m-r_K$. Surjectivity and the radical formula imply $\ker f=C[7]$. Thus $u=m$, all of $\operatorname{Sha}(B/F)[7^\infty]$ comes by restriction, and the norm on free points is onto.

### 2.2 The cost that the leading term can afford

For $B=A'$ put $Z=\prod_{\ell\ne7,29}\#\operatorname{Sha}(B/F)[\ell^\infty]_{\rm new}\ge1$. Let $V'_d$ be a lower bound on $\sqrt{\operatorname{Reg}(N)}$. The relative leading coefficient is $H^*(1)$ for $H(w)=L(A/F,w)/L(A/K,w)$, and $\mathcal B=\frac12\log|H^*(1)|$. With $p_*'$ a lower bound on $\log(\Omega_K c_K)$ for $A'$, the exact-index version of Fano Proposition 11.2 gives
$$
(2+m+s/2)\log29+\tfrac e2\log7+\tfrac12\log Z
\le(2+m)\log29+\mathcal B-3p_*'+\tfrac m2\log7-\log V'_d . \tag{3}
$$
Indeed the period and component products each go to their seventh power and torsion cancels. The Sha ratio is $29^s7^{b-k}Z$. Taking half logarithms after inserting the regulator ratio proves (3).

The analytic estimate in Fano §14.2 is $\mathcal B\le B_d$. Under H one can use **$B_d-0.60$**. The $0.60$ term covers possible negative mass against the nonnegative residual kernel $Q$. Section 15.2 supplies a positive measure for each character, and removing the central atom leaves a positive measure. Let $p_*,V_d$ be the original estimates for $A$. The imported unmodified expression is
$$
x_m=2+m+\frac{B_d-3p_*+(m/2)\log7-\log V_d}{\log29}\le68.229379
\qquad(0\le m\le10).
$$
The change in $3p_*$ is at least $42\log3+6\log3.78$ by §15.3. A further saving below comes from **real** places.

### 2.3 A real-place improvement to the positive definite height correction

Keep the finite local inequalities for $A'$ of §15.3 unchanged. Write $l=\log150800$, $u_0=\log150900$, $l<L_0<u_0$ and $L'=L_0/3$. In the coordinates of §15.3 the archimedean torus has periods $2\pi i,-L'+\pi i$. The real circle is horizontal. Indeed the original shortest scale $\alpha$ is purely imaginary, so the coordinate change to first period $2\pi i$ is real. The isogeny has real differential, the twist is positive and the real locus is connected.

The normalized Green kernel $H_0$ has mean zero and Laplacian $1/L'-2\pi\delta_0$ on the torus. Average its translates by $z-z'$ for independent uniform disks of radius $\rho$. The resulting continuous kernel is positive definite since each nonzero Fourier coefficient is positive times a squared modulus. Off zero it is at most $H_0+\rho^2/(4L')$ by the superharmonic disk inequality. On the diagonal its value is
$$
h_{\rm new}(0)-\log\rho+1/4+\rho^2/(4L'),\qquad h_{\rm new}(0)<1/3+1/1000 .
$$
These are the disk estimates of §§14–15. Now **on the real subgroup**, the modes constant there are exactly $\exp(2in\operatorname{Im} w)$, $n\ne0$. Before smoothing each has coefficient $1/(4n^2L')$ by the Laplacian and area $2\pi L'$. Subtract all these constant modes after smoothing. The remaining restriction is still positive definite. With $Y=\operatorname{Im}(z-z')$ their sum on the subgroup is
$$
\frac1{L'}\mathbf E\left[\frac{\pi^2}{12}-\frac\pi2|Y|+\frac{Y^2}2\right]
\ge\frac1{L'}\left(\frac{\pi^2}{12}-\frac{\pi\rho}{2\sqrt2}+\frac{\rho^2}4\right).
$$
This is the Fourier series of the second Bernoulli polynomial for $|Y|\le\pi$, with $\mathbf E Y^2=\rho^2/2$. The last term cancels the disk loss. Restriction before subtraction is essential. On a complex place these modes are nonconstant.

Use $\rho_c=0.15,\rho_r=0.03$. The real fraction of embeddings is $2/30=1/15$. With $c'=\log(11)/12+45\log(2)/192+\log(29)/900$ and $C'_0=\log(11)/12+\log2+\log(29)/30$, the new height inequality $|x|^2\ge M_1+\Psi(x)$ for $0\ne x\in N$ has
$$
\begin{aligned}
 M_1/420&=c'-\frac{14}{15}\frac{3\rho_c^2}{4l}
 +\frac{\pi^2/12-\pi\rho_r/(2\sqrt2)}{5u_0}>0.377,\\
 1+\Psi(0)/M_1&\le D_1=
 \frac{C'_0+1/3+1/1000-\log\rho_c+1/4+(\log5)/15}{M_1/420}<9.6 .
\end{aligned}
$$
The diagonal estimate follows by adding back the chosen constant to the centered correction. The subtracted modes cancel and using a lower bound for the constant can only decrease this sum. Equivalently one may decrease the displayed $M_1$ using $707/500<\sqrt2$ as in the replay. All corrections pull back along additive lifts of a basis of the free lattice. The archimedean singularity at zero was used only off the origin for actual points.

For $d>0$ both the elementary volume estimate and the Gaussian linear programming bound of §14.2 scale as $M^d/D$ at fixed $d$. For the Gaussian case the nonnegative Fourier transforms give a nonnegative sum of the product of the Gaussian test and $\Psi$ on the lattice. Only its diagonal value enters the bound. Thus the original witnesses still apply, with
$$
\log(V'_d/V_d)\ge J_d:=d\log(377/763)+\log(473/960),\qquad J_0=0 .
$$
Here the old $M/420<0.763$ and $D_*>4.73$. Inserting in (3) yields the new inequality
$$
\boxed{
2+m+s/2+\frac{\lvert u-m\rvert\log7+\log Z}{2\log29}
\le x_m-\frac{42\log3+6\log3.78+0.60+J_d}{\log29}.
} \tag{4}
$$
The stronger version with $e$ in place of $\lvert u-m\rvert$ will be used for equality.

### 2.4 VERIFIED_EXACT · Arithmetic of the comparison

[Independent Fraction replay](astra_budget_probe.py) · [pinned inputs](astra_spectral_inputs.json) · [output](astra_budget_probe.json). Entries are upper endpoints rounded outwards. The old column precedes the period change.

| $m$ | $x_m$ | Right side of (4) | Integer upper bound for (1) |
|---:|---:|---:|---:|
| 0 | 67.340705 | 51.090259 | 51 |
| 2 | 65.871524 | 51.087511 | 51 |
| 4 | 65.574044 | 52.046255 | 52 |
| 6 | 65.870161 | 53.598596 | 53 |
| 8 | 66.844829 | 55.829487 | **55** |
| 10 | 68.229379 | 58.470261 | 58 |

The script evaluates §15 (49) at the final prime buckets, obtaining upper bounds $13.791832,11.931105,12.579168$. The second and evenness give $m\le10$. It computes the triangle corrections, verifies nonnegativity of the three Laguerre polynomials in each needed dimension $2d=36,48,60$ by exact Bernstein subdivision, and checks the comparison with rational interval arithmetic. For instance the $d=30$ signs require 75, 28 and 80 leaves. The script imports [Rudd's prime tables and witnesses](https://github.com/tavisrudd/sym5-fano-selmer/tree/c17961018a690fd00adffe0eaca4329b4b83d8d4/verification) and the manuscript's analytic estimates, including the kernel minorant. It does not regenerate the 579,626,879-prime stream, independently certify the minorant, or establish H.

### 2.5 Proof of (A) and equality conditions

Already $m\le8$ gives **55**. If $n_5+n_3=58$, then $m=10$, $2+m+s/2=58$ by integrality, and $s=92$. Equations (3)–(4) leave
$$
\tfrac e2\log7+\tfrac12\log Z
\le(68.229379-58)\log29-42\log3-6\log3.78-0.60-J_{30}
<1.584<\log7 .
$$
Since $e$ is even, $e=0$. Section 2.1 proves $u=10$, proving (A). In particular **any** discrepancy in this separate 7-Selmer dimension rules out 58. Even without identifying $u$, a failure of norm surjectivity on free points or of surjectivity on 7-primary Sha suffices.

Also $Z=1$. Otherwise a prime $\ell\ne7,29$ contributes. Its valuation is even by the square orders, and is divisible by $\operatorname{ord}_7(\ell)$ by decomposing the successive $\ell$-layers of the new part into nontrivial $\mathbf F_\ell[C_7]$ simples. For $\ell=2,3,5$ these orders are $3,6,6$ respectively. Thus $\sqrt Z\ge8$ for such a prime, and any prime $\ell\ge11$ costs at least 11. Both exceed the allowance.

Finally $\dim Y^+=56$ forces the entire new 29-primary Sha to have **only** the $\chi,\chi^{-1}$ components, each killed by 29 and of dimension 46. Indeed the point contribution is ten, and the dimension of a group's 29-torsion can equal its length only when it is elementary. In the same situation Fano Corollary 13.4 gives $n_{13}+n_{11}\le16$ and $n_{21}+n_{19}\le20$. These consequences concern equality of the **sum**. Equality of $n_5$ alone also forces $n_3=0$.

## 3. NEW_LEMMA_CANDIDATE · A discrete 3-isogeny obstruction

Continue to assume H and $n_5+n_3=58$. Write $N,N'$ for the free norm kernels of $A,A'$ and $3^t=[N':\phi N]$. The dual isogeny gives $3N'\subset\phi N$. The quotient is killed by the group norm and is an $\mathbf F_3[C_7]$-module. Since 3 has order six modulo 7, $t\in6\mathbf Z$ and $0\le t\le60$. The canonical pairing scales by three, whence
$$
\sqrt{\operatorname{Reg}(N')}=3^{30-t}\sqrt{\operatorname{Reg}(N)}\ \ge\ 3^{30-t}V_{30}.
$$
In (3) use this lower bound in place of $V'_{30}$. Even discarding the extra 7 and $Z$ costs gives
$$
t\ge30-\frac{(68.229379-58)\log29-42\log3-6\log3.78-0.60}{\log3}
>48.4548.
$$
Consequently $t=54$ or $60$. This step needs no Fourier improvement.

Divide relative BSD for $A$ by relative BSD for $A'$. The period ratio for $A'$ over $A$ is $3^{14(7-1)}$, with equal component products. The $7$-indices $j$ agree since $\phi$ is invertible at 7. The regulator ratio for $A'$ over $A$ is $3^{60-2t}$. The new 3-primary Sha of $A'$ vanishes by $Z=1$. That of $A$ maps into it and is therefore killed by 3. In particular
$$
\boxed{\quad
\big(t,\ \dim_{\mathbf F_3}\operatorname{Sha}(A/F)[3^\infty]_{\rm new}\big)
\in\{(54,36),(60,24)\} .
\quad} \tag{5}
$$
The second coordinate is $84+60-2t$. Equivalently the new **3-Selmer** dimensions of $(A,A')$ must be $(96,60)$ or $(84,60)$. Torsion makes no new contribution by Fano Proposition 11.2. Likewise the new 2-Selmer dimension on $A'$ must be 60. These are concrete ways of falsifying the equality branch. No assertion that one of them fails is needed for the proof.


## 4. STRUCTURAL_OBSTRUCTION · Where the three logarithm rows stop

In [*Simultaneous Elliptic Descent*, Theorem 1.1 and §4](https://github.com/tavisrudd/adjacent-odd-descent), the degree-five and degree-three evaluations at a line generator $e$ are $v^5\mapsto\det(e,v)^4v$ and $v^3\mapsto\det(e,v)^3e$, with the determinant twists understood. The polynomial module is $V\otimes\operatorname{Sym}^4V\det^{-2}=M_5\oplus M_3$, $V=E[29]$. Let $P=\ker(S:Y^+\to Y^-)$ be the paired image, $R:Y^-\to P$ the reverse transform, $\beta=\operatorname{rank}(S|Y^+)$ and $c=\operatorname{rank}((a_1,a_2)|P)$. At 29 the elliptic pullback $D$ has slots $1,2,28,29,30$. Its intersection $J$ with the finite condition $L=L_5\oplus L_3$ has slots $28,29,30$. Each of $L,D$ is maximal isotropic in a **symmetric** ten-dimensional local Tate space.

Let $X$ be the localization image with the condition at 29 relaxed. Poitou–Tate gives $X=X^\perp$. Reduce by $J$ to $J^\perp/J$ and intersect the reduced $X$ with the complementary planes $L/J,D/J$. The latter intersection has dimension $c$. After removing both intersections the remaining graph is invertible alternating, hence has even dimension $2h$. Writing $I_5,I_3$ for the two finite global images in $L/J$, and $v$ for the rank of $a_{28}$ on $\ker(a_1,a_2)|_P$, this gives, with the intersection calculation of adjacent (4.1),
$$
\begin{aligned}
\dim(I_5+I_3)&=2-c-2h,& \dim(I_5\cap I_3)&=v,\\
n_5+n_3&=\dim Y^+-\beta+2-2c-2h,& 2h&\le2-c.
\end{aligned} \tag{6}
$$
Here $\dim I_3\le1$. The global preimages of $J$ coincide in the two counts. Their codimensions are $2-c-2h$ and $c$, explaining the factor two.

**Corollary 4.3 precisely.** Joint inverse rank at least one on $1,2,28$ gives $h=0$ and the individual localization ranks modulo the first lines differ by at most one. Joint rank exactly one **on $P$** gives $2-c,1-c$ in some order. Joint inverse rank two gives both ranks $2-c$ by Theorem 4.2. A vector with $a_1=a_2=0,\ a_{28}\ne0$ forces $v=1$, hence $n_3\ge1$. It can leave $c=0$. In particular forcing $h=0$ by itself saves nothing in the upper bound. The gain for $n_5$ in this example comes from **subtracting the cubic**.

### A sharp countermodel to deductions from (6)

Take hyperbolic bases $e_i,f_i$ for $0\le i\le4$, with $\langle e_i,f_j\rangle=\delta_{ij}$ and same-side pairings zero. Indices $0,1,2$ belong to the quintic, $3,4$ to the cubic. Put
$$
L=\langle e_0,\ldots,e_4\rangle,\quad
J=\langle e_0,e_3,e_1+e_4\rangle,\quad
X=\langle f_0,e_1,e_2,f_3,f_4\rangle .
$$
The first lines are $e_0,e_3$. The relaxed image splits by powers and is self-annihilating. Every isotropic $D$ meeting $L$ exactly in $J$ is
$$
D=J+\langle f_1-f_4-t e_2,\ f_2+t e_1\rangle,\qquad t\in\mathbf F_{29},
$$
since $D/J$ is a skew graph. A vector in $D\cap X$ must lose its $f_1,f_2$ coordinates and hence belongs to $J\cap X=0$. Thus finite image ranks are $(2,0)$, and the map from the quintic image onto $L/J$ is onto. Add 56 strict quintic dimensions mapping to zero, and no strict cubic dimensions. Then
$$
(n_5,n_3,\dim P,c,h,v)=(58,0,56,0,0,0).
$$
One may take $\dim Y^+=56$, $S=0$ at this level. For instance 56 strict directions are also compatible with a nondegenerate alternating form on a residual finite quotient and rational rank two. [Exact check of all 29 graphs](astra_duality_probe.json).

This is a sharp **linear algebra** obstruction for local duality, ranks and the dimension allowance. It constructs no global Galois group, point, Sha element or compatible arithmetic tower. It shows why two independent localizations at 29, even granting the later [local period calculation](https://github.com/tavisrudd/sym5-fano-selmer/tree/c17961018a690fd00adffe0eaca4329b4b83d8d4/verification/plane29), need not shorten this bound. An upper bound on the strict kernel requires another input.

## 5. NEW_LEMMA_CANDIDATE · Resolving the two pure lines by two more coefficients

The original three rows discard the individual first lines. Here is an explicit way to read them. The normalization of the uniformizer matters.

Put $p=29,\ q=p^2,\ W=\mathbf Q_p(E[p])$, $v_W(p)=840$, $T=-x/y$. Choose $\lambda^{840}=p$ with $\lambda/T(e)\equiv1$ in the residue field. This exists by Hensel since $[p](T)\equiv-T^q\bmod p$ as a series, from $\mathrm{Frob}^2=[-p]$ on the reduction and odd negation in this parameter. Thus $T(e)^{840}/p\equiv1$. Use $\pi=\lambda^{28}$ and $\eta=1$ in adjacent (1.2). An element stabilizing the line multiplies $\lambda$ by a root of unity reducing to the prime-field scalar on $e$, so it fixes $\pi$. This gives the required line uniformizer with $\pi^{30}=p$.

**Claim.** In the forward paired image with $a_1=a_2=a_{28}=0$, the coordinates $(a_{29}:a_{30})$ of the pure quintic and cubic lines are respectively
$$
(-2:3),\qquad(1:1).
$$
In particular on an inverse subspace $W^-\subseteq Y^-$ let
$$
c_{-}=\operatorname{rank}(a_1,a_2),\quad
v_{-}=\operatorname{rank}(a_{28}\vert_{\ker(a_1,a_2)}),\quad
W^-_0=\ker(a_1,a_2,a_{28}),\quad
d_3=\operatorname{rank}((a_{29}-a_{30})|_{W^-_0}).
$$
Then
$$
\boxed{\ n_3\ge v_{-}+d_3,\qquad
n_5\le 2+\dim Y^+-\beta - 2c_{-} - v_{-} - d_3.\ } \tag{7}
$$
In particular **a single inverse vector invisible to the three old rows, with $a_{29}\ne a_{30}$, suffices for 57 under H**.

**Proof of the normalization.** Restrict to $G_W$. The formal points of parameters $\pi^{30},\pi^{29}$ represent the two individual slots because the logarithm error has valuation at least twice the parameter valuation (adjacent Lemma 3.1). Write
$$
f(z)=\frac{[p](\lambda z)}{p\lambda}
=z-z^q+\sum_{n\ge2}d_n\lambda^{n-1}z^n,\qquad d_n\in\mathbf Z_p .
$$
For a division point of the first parameter, $f(z)=\lambda^{-1}$ and $v_W(z)=-1/q$ by the Newton polygon. Thus
$f(z^p)-\lambda^{-p}$ has positive valuation. Indeed the correction terms at $z^p$ have valuation at least $n-1-n/p>0$, those at $z$ have valuation at least $n-1-n/q$, and mixed binomial terms in the $p$-th power have valuation at least $840-p$. Translating the series by $z^p$ leaves integral nonconstant coefficients and a unit linear coefficient. Hensel gives $z'\equiv z^p$ modulo positive valuation with $f(z')=\lambda^{-p}$, as required for $\pi^{29}$.

Identify $V$ with $\mathbf F_q$ via the residue of $T/\lambda$. The two Kummer cocycles are then $u(g)=\overline{gz-z}$ and $u(g)^p$. Formal differences agree with ordinary differences after dividing by $\lambda$ and reducing, since both division parameters have valuation at least $1-1/p$. The denominator of $v_W(z)$ forces the first cocycle onto $V$ since there are only $q$ division points. It factors through break one. Use $1/z$ as uniformizer in its totally ramified degree-$q$ extension. The translation differences of $z$ are units for every nonidentity conjugate, hence those of $1/z$ have upstairs valuation two.

Over $\mathbf F_q$ use inertia eigenvectors $X,Y$ giving coordinates $(u,u^p)$, so $e=X+Y$. The first column of a break-one class has inertia weight one, since the slot-30 point is rational over $\mathbf Q_p$ and $u$ identifies the first unit grade with $V$. There is no equivariant valuation contribution. In $M_j$ the unique such monomial is $X^{(j+1)/2}Y^{(j-1)/2}$ with its twist. If $s_0=\det(X,Y)$, polarizing the two evaluations gives
$$
\alpha(X^3Y^2)=s_0^4(3X-2Y)/5,\qquad
\beta_{\rm ev}(X^2Y)=s_0^3(X+Y).
$$
The $u$-column has $X$ coefficient $a_{30}$ and $Y$ coefficient $a_{29}$. This proves the slopes.

By adjacent Proposition 4.1 the reverse transform multiplies slots $1,2,28,29,30$ by $(-4,1,1,-4,6)$ up to a common nonzero scalar, killing the other slots. In the last two coordinates the cubic projection is proportional to $3(-4a_{29})+2(6a_{30})$ and the quintic projection to $2a_{29}+3a_{30}$. Once the first three rows vanish the transformed vector comes from a global finite pair. Its two components are individually global finite classes. A nonzero pure cubic counts independently of the $v_{-}$ quotient directions, proving (7) by (6). [The probe](astra_duality_probe.py) sums the multipliers over all 30 norm-one roots in $\mathbf F_{841}$ and checks all 841 tail pairs. It finds 28 nonzero vectors on each pure line and 784 with both components.

### A bound from all thirty forward coefficients

In fact the pure line gives a test on **the whole of $Y^+$**, without first computing $S$. Let $\mathcal B_5$ be the line in the 30-slot logarithm space supported on slots $29,30$ with slope $(-2:3)$. For any measured forward subspace $W^+\subset Y^+$ set
$$
\rho_5=\operatorname{rank}\big((a_1,\ldots,a_{28},3a_{29}+2a_{30})|_{W^+}\big).
$$
Then
$$
\boxed{\quad n_5\le 2+\dim Y^+-\rho_5 .\quad} \tag{8}
$$
Indeed, in the finite quintic Selmer group impose localization in the first ramification line. This costs at most two dimensions because $\dim L_5=3$. The resulting group injects by (1.1) into $Y^+$ and its measured local image lies in $\mathcal B_5$ by the slope computation. The preimage of that line in $Y^+$ has codimension at least $\rho_5$. This proves (8).

There is an exact refinement. Let $D_5$ denote the 29 rows defining $\rho_5$, now taken on the whole forward space, and let $n_3^{\rm str}$ count finite cubic classes with zero localization at 29. Then
$$
n_5=\dim Y^+-\operatorname{rank}(S,D_5)+\dim I_5-n_3^{\rm str}.
$$
Indeed $\ker(S,D_5)$ corresponds by the local injection to precisely the preceding quintic subgroup plus the strict cubic group. The quintic subgroup has codimension $\dim I_5$. Since $\dim I_5\le 2-c-2h$, one may subtract a further $c_{-}$ in (8). If only inverse rows are available, take $W^+=R(W^-)$, obtaining $\rho_5=c_{-}+v_{-}+d_3$ by successive kernels. This recovers (7) after retaining $\beta$ in the stacked rank on the full space. With data from both directions one can instead take $W^+$ to be the sum of the measured forward space and the transformed inverse space, counting each independent row only once.

Thus under H **one forward point outside this explicit line rules out $n_5=58$**. Even without slope normalization, two independent forward elliptic localizations suffice. If $n_5=58$, the ten-dimensional $\chi$ point contribution has local rank at most one. At least nine independent residual point classes must be divisible by 29 locally at every place above 29. Indeed the slots compute the Kummer condition after prime-to-29 restriction, and Galois transport gives every other place. This differs from having two localizations in the rational quintic group, as the model in §4 shows.

**Additional equality test from the integral transforms.** The Teichmüller lifts in adjacent Proposition 4.1 act on the two point lattices over $\mathbf Z_{29}$ by the same restriction, transport and trace correspondences. Each has rank $m$ as a lattice, and the compositions are $29I$. The Smith exponents of $S$ are 0 or 1, so the ranks modulo 29 of $S$ and $R$ on points sum to $m$. The Kummer maps are injective there. Equality at 58 requires $\beta=0$, hence the inverse point transform must surject onto the forward point part. This imposes a condition on actual points which the abstract countermodel does not test.


## 6. VERIFIED_EXACT · Local arithmetic and separation primes

[Python source](astra_local_probe.py) · [full integer coefficients and reductions](astra_local_probe.json). The script counts the projective cubic by a square histogram, checks the residue sum at odd primes, and uses two constructions of the Euler polynomial. At a singular prime the projective model count includes the singular point.

For $E:y^2=x^3-x^2-77x+289$ one obtains
$$
c_4=3712,\quad c_6=-227456,\quad \Delta=-2^8\,11^3,\quad j=-199794688/1331 .
$$
The model is minimal by the discriminant valuations. At 2 translate $x=X+1,y=Y+2$. The coefficients $[0,2,4,-76,208]$ give separable Tate cubic $T^3+T^2+T$ with one rational root, hence type $I_0^*$, $c_2(E)=2$ and $f_2=8+1-5=4$. At 11 the node $(8,0)$ has slopes $\pm1$, hence split $I_3$, $c_{11}(E)=3$, $f_{11}=1$. Thus $N_E=176$.

For the untwisted motivic factor $P_{5,p}(X)=\det(1-\mathrm{Frob}_pX)$, the local $L$-factor is its reciprocal at $X=p^{-s}$. At good primes let $t_0=2,t_1=a_p,t_j=a_pt_{j-1}-pt_{j-2}$. Pair opposite weights to get
$$
P_{5,p}(X)=\prod_{i=0}^2(1-p^i t_{5-2i}X+p^5X^2).
$$
The script also checks the six Newton identities with power sums calculated by a symmetric-power recurrence. For the residual $M_5$ at a good $p\ne29$ the variable instead scales by $p^{-2}$. At $p=\ell$, reducing the Euler polynomial provides no unramified residual Frobenius interpretation.

| $p$ | 2 | 3 | 5 | 7 | 11 | 13 | 23 | 29 | 71 | 83 | 97 | 181 | 233 | 971 | 1567 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $a_p$ | 0 | −1 | −3 | −2 | 1 | −4 | 3 | 0 | −15 | −6 | −7 | −13 | −24 | 15 | 52 |

Sample coefficient vectors, constant first, with all 21 primes in the JSON.

| $p$ | mod 5 | mod 7 | mod 29 |
|---|---|---|---|
| 3 | 1,1,3,0,4,4,2 | 1,2,6,2,2,1,6 | 1,16,19,7,6,22,26 |
| 5 | 1,3,0,0,0,0,0 | 1,5,1,4,3,3,6 | 1,15,0,0,0,10,5 |
| 7 | 1,2,2,0,4,3,3 | 1,4,0,0,0,0,0 | 1,15,3,23,19,12,7 |
| 13 | 1,4,3,0,4,1,2 | 1,4,3,2,4,4,6 | 1,14,8,21,19,11,13 |

At 29, $P_{5,29}=(1+29^5X^2)^3$. At 5 the exact determinant $P_{5,5}(5^{-2})=10044/125\equiv14\bmod29$ rules out global residual invariants. At 2 and 11 the polynomials are $1$ and $1-X$. The dyadic twist by $-1$ acquires good reduction after $\lambda^3=2$ with the scaled equation in Fano Lemma 7.1. The wild sign character has break one and acts as $-1$ on odd powers, giving quintic exponent $6+6=12$. At 11 the single monodromy block gives exponent five. Thus $N_5=659664896$. The local signs at $(2,11,\infty)$ are $(-1,-1,+1)$ by Lemma 7.1. The sign computation uses the local epsilon-factor argument there, beyond the point counts.

### Local finite conditions

* At 2, wild $-I$ excludes invariants for all three coefficient primes. The residual $H^1$ vanishes by duality and Euler characteristic. The prime-to-coefficient Tamagawa contribution is one.
* At 11, stack $\tau-1$ and $\mathrm{Frob}-1$ in $w_i=b_i e_1^{5-i}e_2^i(-2)$, with $b_i=1$ or $\binom5i$. The upper entries of the first are $\binom ji3^{j-i}b_j/b_i$ for $i<j$. The second is diagonal with entries $11^{3-i}-1$. A Tate basis with this Frobenius lift exists since the Tate valuation 3 is a unit at all three coefficient primes. Rational $H^1$ vanishes. The integral finite group is the boundary of the discrete invariants, so the stacked Smith exponents give its length. The unramified group uses $11^3-1$ on the toric line.

| $\ell$ | Nonzero Smith valuations at 11 | $\#H^1_f(T)$ | $\#H^1_{\rm ur}(T)$ | $c_{11,\ell}$ |
|---:|---|---:|---:|---:|
| 5 | 1,1 | 25 | 5 | 5 |
| 7 | 1 | 7 | 7 | 1 |
| 29 | none | 1 | 1 | 1 |

* At 5 and 7 the curve is ordinary. The six graded characters have cyclotomic exponents $i-2$ and residual unramified factors $a_\ell^{5-2i}$ for $0\le i\le5$. The positive part $i\ge3$ has rank three, and no quotient character is trivial. The ordinary subspace gives the finite condition as in Fano Proposition 4.1 and Lemma 6.1. At 5 distinguish the divided-power and coinvariant lattices. The cycle index on the latter is five and cancels $c_{11,5}$ in the leading-term comparison. **The diagonal factor $c_{5,5}$ is unresolved in §7.11.** The good-reduction Fontaine–Laffaille computation gives $c_{7,7}=1$ and applies also at 29 with the same de Rham volume convention.
* At 29 the inertia exponents of $M_5$ are $-55,-27,1,29,57,85\bmod840$ and those of $M_3$ are $-27,1,29,57$. They give no invariants. Over the torsion field the finite quintic breaks are $1,57,85$, and the cubic breaks $1,57$ (Fano Proposition 7.20 and §13). In particular the finite dimensions are three and two. The pole hypotheses hold since $29\nmid3$ and $11^4\equiv25\bmod29$. Supersingular inertia is irreducible and the Tate transvection at 11 has a conjugate with a different fixed line. Their powers give the two elementary subgroups, and the determinant is surjective. This proves the full residual image used here.

### NEW_LEMMA_CANDIDATE · Exactly which good Frobenius classes see only the quintic?

For $g\in\operatorname{GL}_2(\mathbf F_{29})$ put $d_g=\det g$. The fixed spaces satisfy $M_5^g\ne0,\ M_3^g=0$ precisely in the following two cases.

| Type | Test | Quintic width | Examples of $p$ |
|---|---|---:|---|
| Split | $\operatorname{ord}(d_g)\in\{7,14,28\}$, $\operatorname{tr}g=d_g^6+d_g^{-5}$ | 1 | 13, 83, 181 |
| Nonsplit | $d_g=1,\ \operatorname{tr}g\in\{5,23\}$ | 2 | 233, 1567 |

Indeed the four middle weights of the quintic are the cubic weights. A separating eigenvalue must satisfy $\alpha^5=d_g^2$. In the split case this gives $\alpha=d_g^6$, $\beta=d_g^{-5}$ as 5 is invertible modulo 28. The two cubic extreme weights are $d_g^{17},d_g^{-16}$ and the others are $\alpha,\beta$. Requiring that none of these four weights equal one gives the listed orders, and the second quintic extreme is then $d_g^{-27}\ne1$. In the nonsplit case the conjugate also obeys the equation. Multiplying gives $d_g=1$, so the roots are primitive fifth roots with trace satisfying $t^2+t-1=0$. Repeated roots cannot separate, including in the Jordan case. The exact enumeration checks 812 companion classes and 28 scalars.

Thus $71,971$ each have widths $(1,1,1)$ for $(M_1,M_3,M_5)$, whereas at $23,97$ they are $(0,0,0)$ at coefficient prime 29. A width bounds the number of available coordinates. The actual evaluation rank may be smaller. A separating prime can isolate an auxiliary row. Adding that row as a zero requirement without bounding the lost global dimensions would be circular. Fano Proposition 7.20 already explains the two available coordinates at 233.

## 7. STRUCTURAL_OBSTRUCTION · Isogenies, tensor products and the tower

**Two uses of degree three.** With $J(z)=(z+27)(z+3)^3/z$,
$$
J(729/z)=\frac{(z+27)(z+243)^3}{z^3}.
$$
At $z=-11,\ T=729/z=-729/11$, this gives $J(z)=8192/11$ and $J(T)=j(E)$. The twist factor $9(5z-729)/(z^2(z-5))=(-21/11)^2$ identifies the second marking over $\mathbf Q$. This is the $zT=729$ equality of [THREADS](raw_t0/n3/tavisrudd_THREADS.md) and Fano Lemma 2.2. It identifies models. It supplies no third rational class. Changing curves inside BSD increases the available period by $3^{14}$ over $K$, which is essential in (3).

**Clebsch–Gordan.** For the centrally twisted tensor product at 29,
$$
(\operatorname{Sym}^3 V\otimes\operatorname{Sym}^2 V)\det^{-2}
\simeq M_5\oplus M_3\oplus M_1.
$$
The splitting is integral since the Young symmetrizers in degree five have unit denominators. The rational finite functor and its integral inverse image split under these projectors. This gives a direct sum of Selmer groups. Subtracting a linear summand from a bound on the **pair** would double-count it. In fact (1.1) of the adjacent paper uses $V\otimes\operatorname{Sym}^4V$ and has already removed the linear summand. A shared Euler root or a few equal traces do not identify the two distinct irreducible residual modules. The [BST line-field bound](raw_t0/n3/sym3-bst-selmer/sym3_bst_selmer.tex) uses $j=\ell-2$ and its cubic applications are at 5 on different curves. At 29 the corresponding degree is 27.

**Tower exclusion, even after passing to $F$.** At positive depths $n=3j$ the [tower](raw_t0/n3/sym5-griffiths-tower/independence.tex) gives $U_n=\operatorname{Ind}_{H_n}^{G_n}\epsilon_n$ of dimension $3^n$ with nontrivial quadratic $\epsilon_n$. A common finite splitting group for finitely many such modules has order divisible only by 2 and 3. Indeed [tower.tex](raw_t0/n3/sym5-griffiths-tower/tower.tex) constructs the splitting fields from $3$-power torsion fields ($|\operatorname{GL}_2(\mathbf F_3)|=48$) and square roots. Thus at 29 taking invariants is exact by averaging. Frobenius reciprocity kills the invariants of each signed permutation module, also after reduction and passage to subquotients. This last assertion uses the natural signed lattice, or the averaging idempotent on any stable lattice. The trace of a path class vanishes by the sign already over its path field.

For a stronger conclusion, the Galois closure of the line construction lies in the projective 29-torsion field with group $\operatorname{PGL}_2(29)$. Its only possible nontrivial solvable quotient is the determinant square class, since $\operatorname{PSL}_2(29)$ is nonabelian simple. The subgroup fixing $F$ contains $\operatorname{diag}(2^7,1)$ modulo scalars, which has nonsquare determinant and $\delta^{16}=1$. Consequently $F$ does not contain the quadratic subfield. Its intersection with the tower splitting field is $\mathbf Q$. The tower group is therefore still the full image of $G_F$. In fact the normal closure of $F$ can intersect the tower in at most the quadratic field, which cannot give an invariant of an irreducible $U_n$ of dimension $>1$ either. Thus no new invariant of these modules appears by moving to $F$.

The [stdlib tower replay](raw_t0/n3/sym5-griffiths-tower/verification/replay.sh) passed the period-three, finite-field, transport, Serre-level and incidence tests. The published independence is **modulo seven over extensions**. At depth three $2+27=29$ counts directions there. Neither the dimension at depth three nor the tower's local detector at 23 gives a new class in $Y^-$ at coefficient prime 29. The argument excludes direct invariant or trace transfer. It does not rule out a new correspondence outside this representation.


## 8. STRUCTURAL_OBSTRUCTION · The central zero and the Foundation-0 comparison

The useful common statement is a **parity and first nonzero coefficient test**. For a nonzero analytic germ $\Lambda(c+t)=w\Lambda(c-t)$, write $w=(-1)^\epsilon$. There is a unique analytic $g$ with $\Lambda(c+t)=t^\epsilon g(t^2)$. Hence
$$
\operatorname{ord}_c\Lambda=\epsilon+2\operatorname{ord}_0g .
$$
For $w=+1$ the minimal certificate of a double zero is $g(0)=0$ and $g'(0)\ne0$. A nonvanishing completion factor does not change the order. In this example the two tests have different sources.

1. Fano Theorem 7.5 gives rows $(3,0),(6,4)$ at 71 and 971, determinant $12\bmod29$. Already one primitive class survives restriction to $F_0=\mathbf Q(\sqrt3,\sqrt{-11})$, since corestriction multiplies it by four. If the base-change central value were nonzero, the comparison in Proposition 7.10 and §7.9.7 would produce a pairing with exactly one nonzero local invariant. Global reciprocity forbids this. This implication needs the paper’s period and ramification comparison.
2. Artin factorization multiplies the four factors for $1,3,-11,-33$. The last three central values are respectively in $(0.945,0.947),(5.389,5.392),(0.383,0.386)$ by Fano §7.10. Therefore the first vanishes. The positive sign excludes odd order. Lemma 7.3 gives $40.146611<L''(3)<40.146971$, excluding order at least four. These are imported computer-assisted enclosures independent of H.

[Foundation-0/math0#623](https://github.com/Foundation-0/math0/pull/623) treats **$E_5:y^2=x^3-25x$**, the congruent-number curve, with odd sign and a nonzero first derivative at 1. Its subscript labels the number 5. The two examples test different coefficients of the parity-reduced germ. The [Herbert audit](../herbert_bsd_zenodo_25838980/CONVERGENCE_WHYPEEL_RECEIPT.md) also gives a useful obstruction which extends verbatim in weight. At the centre $c=(j+1)/2$ every good-prime eigenvalue of the normalized odd-power block has modulus $p^{j/2-c}=p^{-1/2}$. The direct sum of normal diagonal blocks has norm strictly below one. Its Schatten $k$-sum is $(j+1)\sum_{p\ {\rm good}}p^{-k/2}$, finite exactly for $k>2$. Thus even the third regularized determinant of $I-T$ cannot vanish there. This rules out the direct prime-diagonal explanation of **both** zeros, while leaving the global continuation and reciprocity argument intact.

[[REDACTED_SECRET:private_org_ref]#75](https://github.com/[REDACTED_SECRET:private_org_ref]/pull/75) separates signed cancellation, finite recurrence certificates and comparison rows from an arithmetic zero detector. Here the distinction can be tested explicitly. For $p=29$ the elliptic power traces satisfy $t_{i+2}=-29t_i$, so the whole odd-index progression vanishes and $t_{2i}=2(-29)^i$. The polynomial at this prime still has positive value $(1+1/29)^3$ at $X=29^{-3}$. A Skolem zero progression is insufficient for a central zero. A closed signed sum becomes decisive here only when all but one local invariant have been proved zero and the last is proved nonzero. The [Stepanov–shtuka audit](../lpi476_stepanov_shtuka_skolem_motives/STEPANOV_SHTUKA_ARCHITECTURAL_PEEL.md) supplies no such comparison for this motive.

For [Motives / H&G](../vibe_swarm_hg_witt_motives/SOP27_WHY_PEEL_MOTIVES_RAZOR.md), the precise distinction is between the signed Künneth projection, the realization lattice, and the Abel–Jacobi extension. The cycles have codimension three on $E^5$, are homologically trivial, and give extensions in $H^1$ of the projected $H^5(3)$. A calculation of invariant vectors in $H^6(3)$ cannot decide those extensions. Even the integral projector behaves differently at 5 because $5\mid 5!$. The common lesson for the rank question is to retain the actual map and its kernel. In (2) the radical of the restricted pairing recovers information discarded by an order estimate alone.

## 9. Secondary strike · Same boundaries, different logical groups

**STRUCTURAL_OBSTRUCTION.** [Teufel, Corollary 8.5, (102)](https://arxiv.org/html/2612.48330v1#S8.SS3) allows an arbitrary gate on **one block of $w$ sites**. Under Theorem 2.1, $0<E<\min(\Delta_\ell,\Delta_r)$ and $L\ge\max(L_0,3w)$, its target is $W\otimes I$ on the full ground-edge tensor product. The error is in operator norm. It need not be zero, and the corollary alone makes no continuous choice of polar extensions. The [cached HTML](raw_t0/n3/arxiv_2612.48330v1.html) retains the formulas missing from parts of the text extraction.

[Rudd, *AME-LU*, §8](https://github.com/tavisrudd/ame-lu) counts one reference and $2m-1$ physical outputs. The path is a product on the outputs with exact code-preserving endpoints distinct up to phase. For an isometry $V$ with logical dimension $k$ and $P=VV^*$ the average leakage is $\ell_V(U)=\|(1-P)UV\|_F^2/k$. Its peak is at least $\max\{1/4,1-(55/24)(16/25)^m\}$ for AME Choi states with $m\ge2$. Clifford rigidity has extra stabilizer hypotheses. The [linear MDS–CSS classification](https://github.com/tavisrudd/mds-css-transversal-groups) additionally uses the odd-prime code structure, with the Schur-square conductor distinguishing the full $\mathrm{SL}_2$ and torus cases. None of these statements identifies the reference with a spatial boundary.

The exact infinitesimal criterion in finite dimension is the image
$$
\mathfrak l_V=
\left\{V^*(\textstyle\sum_i H_i)V\bmod\mathbf RI :
 H_i=H_i^*\text{ supported on block }i,\ 
 [\textstyle\sum_i H_i,P]=0\right\}.
$$
Differentiate the product stabilizer and exponentiate for the converse. Its projective logical image is compact, so it is finite exactly when $\dim\mathfrak l_V=0$. Detectability of each block suffices, since then every $V^*H_iV$ is scalar. This criterion alone does not select the Clifford group or control approximate gates uniformly in system size.

**VERIFIED_EXACT.** [Exact rank probe](astra_edges_probe.py) · [results](astra_edges_probe.json). With **four qubits and four logical levels** the span of $\{|aabb\rangle\}$ gives dimension 2, while the joint $+1$ space of $X^{\otimes4},Z^{\otimes4}$ gives zero. Two free qubits give 6 and the two-qubit span of $|00\rangle+2|11\rangle,\ |01\rangle+3|10\rangle$ gives zero. Two disjoint gapped chains with independent free ends can have four edge qubits with dimension 12. These disprove a universal count-only threshold. Picking a subcode changes which leakage is measured.

**NEW_LEMMA_CANDIDATE.** The [proof appendix](ASTRA_EDGES_APPENDIX.md) supplies three quantitative results.

* Proposition 8.1 gives one unital completely positive map $\Phi(H)=T_\ell^*(H\otimes I)T_\ell$ with compression error $\delta\|H\|$, $\delta=Ce^{-cw}$. Expanding the square and using $\Phi(H)^2\le\Phi(H^2)$ bounds the generator intertwining error by $\sqrt{3\delta}\|H\|$. Duhamel lifts any piecewise smooth edge path of length $s=\int\|H_t\|dt$ continuously, with peak full-band leakage $\le3\delta s^2$. Conversely a detectable block cannot implement a logical involution with both signs to operator error below $\sqrt2$.
* For **any AME(4,3) Choi encoder** the appendix strengthens the unrestricted product-path peak to $>9148459/36000000>127/500$. It uses pairwise independence of outcomes, a three-outcome Hermitian moment bound, and the full family of reference tests. For the explicit encoder
  $V|x\rangle=3^{-1/2}\sum_{y\in\mathbf F_3}|y,x+y,x-y\rangle$
  the minimum peak for diagonal product paths from identity to logical $\operatorname{diag}(1,\omega,1)$ is **$8/27$**, $\omega=e^{2\pi i/3}$. After removing a common determinant each row is in $SU(3)$. A row moving between different central elements has trace modulus at most one somewhere, so survival is at most $19/27$ there. With $f=(t,t,-2t)$, apply local angles $f_y/3,f_{u-1}/3,f_{1-v}/3$ to basis labels $y,u,v$. They sum to $\mathbf1_{x=1}f_y$ on code triples. Leakage is $4(1-\cos3t)/27$ for $0\le t\le2\pi/3$, attaining the bound.
* Embedding the outputs independently into three qutrit chain edges, fixing their opposite edges, gives a **single physical path** with exponentially small full-band leakage and constant peak leakage from the selected AME subcode. The appendix handles ancillary excursions by convexity in singular values and corrects approximate endpoints by a short comparison path on the three whole blocks. This construction assumes chains with the stated edge factors. It makes no claim of a new bulk phase transition.

## 10. OPEN_FRONTIER · What remains falsifiable

1. Compute $u=\dim\operatorname{Sel}_7(E^{(29)}/K)$ or bound it away from ten. This is an elliptic 7-descent on the degree-30 field, distinct from the rational quintic 7-descent of the original paper. Alternatively any positive new prime-to-$7\cdot29$ Sha on $A'$, or failure of (5), excludes equality. I have no certified value of these groups.
2. The tests (7) and (8) need global elliptic points or Selmer classes with measured coefficients in the chosen uniformizer. The graphs above explain why auxiliary primes or another local digit **without a realized global row** do not force a drop. Even 57 would leave most of the gap.
3. For the qutrit endpoint the unrestricted minimax is bounded below by $9148459/36000000$ and above by $8/27$. The diagonal proof uses a common row determinant which need not persist along arbitrary product paths.

### Reproduction and scope

From this directory, run the following with Python 3.10 or newer and assertions enabled. The first four checks use only the standard library. The tower command runs its arithmetic suite. I did not regenerate the full Fano detector, the large prime stream or the global class groups.

```bash
set -euo pipefail
for name in local duality budget edges
do
  python3 -I -B "astra_${name}_probe.py" | cmp - "astra_${name}_probe.json"
done
bash raw_t0/n3/sym5-griffiths-tower/verification/replay.sh
```

The local [N3 discovery map](DISCOVERY_MAP_N3_TAVISRUDD_SFT_ARXIV48330.md) and [M1 map](M1_MAP_TAVISRUDD_SFT_ARXIV48330.md) identify the questions. The primary sources above control the hypotheses. The new deductions are relative to the cited mathematics, with the finite arithmetic checks specified separately.

## Executive receipt

- The 58 bound here assumes H. The cached paper also gives a direct bound of 179.
- Under H, $m\le8$ gives $n_5+n_3\le55$.
- Under H, $\dim\operatorname{Sel}_7(E^{(29)}/K)\ne10$ gives at most 57.
- Under H, equality forces new 3-primary Sha dimensions 24 or 36 on $A$, zero on $A'$.
- The local duality constraints alone admit $(n_5,n_3)=(58,0)$.
- The inverse test reads $a_{29}-a_{30}$ after the three rows vanish. One forward point outside $\mathcal B_5$ also suffices.
- No global witness or strict numerical drop for the full curve is claimed.
- The tower contributes no new invariant by direct averaging, even over $F$.
- Boundary count fails. The exact projective logical Lie algebra decides finiteness.
- The qutrit diagonal optimum is $8/27$. Unrestricted product paths exceed $127/500$.

