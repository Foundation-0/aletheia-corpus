# Integral spectral braid — what survives at finite level

**31 December 2026 · astra-spectral-unifier · langlands-kdv-shtuka-braid**

For the translation lift of the cusp, the least possible kernel of an intertwiner from a multiplicative block $I_m$ over $\mathbb Z/p^k$ has size $\gcd(m,p^k)$. The same valuation $v_p(m)$ gives the extra delay in the elliptic defect. For fixed $m$, just the constant and linear coefficients of $\det(zI-L)$ control that minimum for a cyclic lift $I+L$. Over $\mathbb Z/25$, two lifts with identical age-five Smith lists give minimum kernels of sizes **1 and 25**. The Fermat sign also has a flag realization once a trivial coordinate is retained. For the cubic surfaces one can encode the evaluated local symbols by a self-dual filtration. Constructing the Brauer class requires additional data.

## Verdict and inputs

N0 marks imported results or standard tools. N1 marks a derivation in this report, without a priority claim. N2 would require a stronger construction or independent novelty evidence. No N2 is claimed.

| Question | N0 input | N1 result | N2 verdict |
|---|---|---|---|
| Cusp and multiplicative reduction | Translation lift, Kodaira labels, Smith theory | Exact jump, cyclic minimum-kernel formula, saturation index and equal-Smith counterexample, §§1–2 | `NO_FORCED_LINK` between conductors |
| Trace and reciprocity | Local symbol formula, finite Ax 7 | Classification of split traces and a signed encoding, with degree and prime obstructions, §3 | `NO_FORCED_LINK` from flags to Brauer classes |
| Fermat and moving legs | Jacobi convention, residual flags | Graph lift criterion, full rank-two census and sign witness, §§4–5 | `NO_FORCED_LINK` from reduced fusion or balance to the sign |

The [extraction](INTEGRAL_SPECTRAL_SKELETON.md) identifies the candidate operators. The following sources fix the geometric inputs.

- [CLOUD2 §§2–4, 8, 12–20](../codex_cloud_blitz_dec31/CLOUD2_SHTUKA_KDV_SPECTRAL_RESULT.md) supplies the field filtration convention, Darboux algebra and integral translation.
- [CLOUD12 §§3–7, 11](../codex_cloud_blitz_dec31/CLOUD12_CUBIC_SURFACE_BRAUER_AND_QUADRATIC_TORSION_RESULT.md) supplies the extending classes, local symbol normalization, vanishing elsewhere, local solubility and Kodaira table.
- [CLOUD3 §§5, 7](../codex_cloud_blitz_dec31/CLOUD3_HODGE_MOTIVES_RESULT.md) supplies the Jacobi eigenvalue interpretation and integral divided-return packets.
- [Swarm 3 §§1, 3–7](../vibe_swarm_w2_unifier/SWARM_W2_UNIFIER_REPORT.md) gives the square-zero obstruction and single-block Smith results. [CLOUD16B §§2.1–2.3](../codex_cloud_blitz_dec31/CLOUD16B_SHTUKA_BRIDGE_RESULT.md) specifies the scalar jump in the finite duality test.

## 1. The valuation jump and the optimal map

Write $R_k=\mathbb Z/p^k$, $v=v_p$, $v(0)=\infty$. Give Smith exponents over $\mathbb Z_p$. At precision $k$ replace every exponent $a$ by $\min(a,k)$, since multiplication by $p^a$ has kernel of that log-size. Use $p$ for the coefficient prime and $\ell$ for the residue characteristic of the bad place.

Let $Nf_i=f_{i-1}$, $Nf_0=0$, on $r=2g+1$ jets, $1\le g$, $r\le p$. Let $C=I+N$ and $U_m=I+mE_{12}$ for $m>0$. In the split Tate description of a multiplicative fiber, $m=v_{\rm bad}(\Delta_{\min})$ is the valuation of the Tate parameter. For $p\ne\ell$, take the roots of unity and roots of the parameter as coordinates. Writing the parameter as a unit times a uniformizer to power $m$, its unit roots of order $p^j$ are unramified by separability and lifting. A normalized tame generator multiplies a uniformizer root by a primitive root of unity, hence the parameter root by its $m$th power. This gives $U_m$ up to unit and basis conventions. An unramified splitting twist leaves inertia unchanged. This uses the Tate description as input. At $p=\ell$ the matrix calculations below are **formal tests only**. No assertion about the full local Galois representation is required.

**Theorem 1.** For $u>0$, $b=v(u)$ and $s=v(m)$ the Smith lists are
$$
 C^u-I:\ (b^{[r-1]},\infty),\qquad U_m^u-I:\ (b+s,\infty).
$$
Brackets denote multiplicity. The minimum size of $\ker B$ among all $B:R_k^2\to R_k^r$ satisfying $CB=BU_m$ is $p^{\min(k,s)}$. Thus a faithful map exists exactly for unit $m$. Over $\mathbb Z_p$ the least index of a full-rank image in its saturation is $p^s$.

**Proof.** In the binomial expansion only $1\le j<r$ occur. Each $j$ is a unit, so
$$
 C^u-I=uN\left(I+\sum_{j=2}^{r-1}j^{-1}\binom{u-1}{j-1}N^{j-1}\right).
$$
The factor in parentheses is invertible by nilpotence. The shift has $r-1$ unit factors. The square of $E_{12}$ vanishes, giving $U_m^u-I=umE_{12}$. Thus at age $p$ the elliptic finite exponent is $1+s$ and the reduced divided defect has rank $\mathbf1_{s=0}$. If $p\mid m$ the residual elliptic action already equals the identity, so $p$ need not be the first return.

For columns $x,y$ of $B$ the only equations are $Nx=0$, $Ny=mx$. Hence
$$
 x=a f_0,\qquad y=b' f_0+ma f_1
$$
with arbitrary $a,b'\in R_k$. Projecting the image to $f_1$ gives at most $|mR_k|$ elements and each fiber has at most $|R_k|$ elements. Dividing the domain size by this bound proves the lower bound. Taking $(a,b')=(1,0)$ attains it. Over the integers of $\mathbb Q_p$ every full-rank image saturates to the bottom two jets, where the determinant is $ma^2$. Minimizing its valuation proves the index statement. In particular reduction of an integral injection can lose faithfulness. ∎

| $m$ in CLOUD12 | bad $\ell$ | $p$ for a tame example | finite exponent at $u=p$ | minimum kernel at $k=2$ |
|---|---|---|---|---|
| 13 | 2 | 13 | 2 | 13 |
| 16 | 2 | 3 | 1 | 1 |
| 18 | 2 | 3 | 3 | 9 |
| 8 | 3 | 5 | 1 | 1 |
| 4 | 5 | 3 | 1 | 1 |

For instance the formal $m=16,p=2$ exponent is 5. Neither 16 nor 5 is a Jordan dimension. The bulk checks include $m=1,9$ too. Additive type IV is excluded.

**Conductor test.** For $k\ge2$ put $S=R_{k-1}$ and let $z$ act by the corresponding operator minus identity. On the cusp, $E=(C^p-I)/p$ has image the bottom $r-1$ jets over $S$. Its annihilator is $(z^{r-1})$ by applying a polynomial to $f_{r-2}$. The powers of $E$ give images of codimensions $0,1,\ldots,r$ modulo $p$, hence depths $(r-1,\ldots,0)$. The conductor of $S[z^2,z^{2g+1}]$ inside $S[z]$ is exactly $(z^{2g})$. Every exponent at least $2g$ occurs, while membership of both $h$ and $zh$ in the smaller ring kills each coefficient of $h$ below $2g$. On the elliptic side the divided image is $mS e_1$, killed by $z$, with annihilator $(z,p^{\max(0,k-1-s)})$. These formulas distinguish the cusp ideal, the multiplicative Artin conductor exponent one, the minimal discriminant valuation and CLOUD12's separate Picard conductor for cubic surfaces.

### 1.1. Optimal maps to any cyclic lift

**Theorem 1A.** Fix $k\ge1$ and let $L$ be a matrix over $R_k$ of size $r\ge2$ whose reduction is one nilpotent block. Write
$$
\chi(z)=\det(zI-L)=c_0+c_1z+\cdots+z^r.
$$
Use valuations capped at $k$, including for zero. Put $t=v(c_0)$, $h=v(c_1)$ and $s=v(m)$ with this convention. Define
$$
\alpha=\max(k-t,t-s-h),\qquad
\delta=\min(k-t,s+h+\alpha-t).
$$
Then
$$
\boxed{\min_{(I+L)B=BU_m}|\ker B|=p^{\min(k+\delta,\ s+2\alpha)}.}
$$
An injection exists exactly when $m$ is a unit and $z^2$ divides $\chi$ in $R_k[z]$. The assertion concerns linear lifts. Only the chosen translation comes with the cusp geometry in the supplied construction.

**Proof.** Choose a row $\lambda$ cyclic for right multiplication by $\bar L$ and lift it. The rows $\lambda,\lambda L,\ldots,\lambda L^{r-1}$ give an invertible change of coordinates since the determinant is a unit modulo $p$. In these coordinates the first $r-1$ rows of $L$ shift upward and the last row is $(-c_0,\ldots,-c_{r-1})$. Put $D=mE_{12}$. Successive rows of an intertwiner must be $w,wD,\ldots,wD^{r-1}$ for $w=(a,b)$. Since $D^2=0$, only the first two rows can be nonzero. The last equation $w\chi(D)=0$ reads
$$
c_0 a=0,\qquad c_0 b=-m c_1 a .
$$
Thus the entire problem reduces to the two rows $(a,b),(0,ma)$ with these constraints.

Write $A=v(a)$ and $d=\min(A,v(b))$. The first equation requires $A\ge k-t$. The second is soluble exactly when $s+h+A\ge t$ because $c_0R_k=p^tR_k$. Consequently the least feasible $A$ is $\alpha$. At fixed feasible $A$, the least $d$ is
$$
d_{\min}(A)=\min(k-t,s+h+A-t).
$$
Indeed if the right side of the second equation is nonzero, every solution has valuation $s+h+A-t<k-t$. Otherwise $b$ ranges over $p^{k-t}R_k$ and $A\ge k-t$. This also handles $c_0=0$.

The first Smith exponent of the two rows is $d$. For $ma$ nonzero in $R_k$ the determinant $ma^2$ of their triangular lift to $\mathbb Z_p$ gives the second exponent $s+2A-d$ before capping. Thus the log base $p$ of the kernel size equals $\min(k+d,s+2A)$. If $ma=0$ in $R_k$, the second row is zero, and the same minimum equals $k+d$ since $s+A\ge k$ and $A\ge d$. Both terms after minimizing over $b$ are nondecreasing in $A$, so $A=\alpha$ attains the stated result. An injection requires $ma^2$ a unit, which forces $c_0=c_1=0$. Conversely those equalities permit $(a,b)=(1,0)$ when $m$ is a unit. For translation $\chi=z^r$ the formula recovers Theorem 1. ∎

## 2. Where the determinant rule stops

**Theorem 2.** Over $\mathbb Z_p$ suppose $T=I+L$ with $\bar L$ a single nilpotent block of size $2\le r\le p$. For $r\le p-2$ the age-$p$ list is $(1^{[r-1]},1+v(\det L))$. The translation in §1 satisfies its own formula even at $r=p$. For arbitrary lifts the following determinantal formula gives every exponent, including both boundaries. At finite precision it yields the capped list.

Put $f(t)=(1+t)^p-1$, $\chi=\det(tI-L)$ and $h=(f-t^{p-r}\chi)/p$. In the basis $1,t,\ldots,t^{r-1}$ form the matrix $H$ whose column $i$ is the remainder of $t^ih$ modulo $\chi$, starting at $i=0$. Let $d_j$ be the minimum valuation of a $j$-minor of $H$, $d_0=0$. Output $1+d_j-d_{j-1}$ through the last finite $d_j$, then infinity thereafter. At $k\ge2$ use Smith elimination on $H$ modulo $p^{k-1}$ and add one, with zero entries capped at $k$ after the addition. At $k=1$ every entry of the list caps to one.

**Proof.** Reduction modulo $p$ gives $\bar\chi=t^r$ and $\bar f=t^p$. The displayed $h$ is integral. A cyclic vector modulo $p$ lifts to a cyclic basis since its iterates have unit determinant. Cayley–Hamilton gives $T^p-I=p h(L)$, represented by $pH$. Row and column operations preserve the ideals of minors by multilinearity and reversibility. On a Smith diagonal their valuations are the successive partial sums, proving the algorithm.

For the short range factor $T^p-I=pL U$, where
$$
 U=I+\sum_{j=2}^{p-1}\frac{\binom pj}{p}L^{j-1}+L^{p-1}/p.
$$
The last term equals $L^{p-1-r}(L^r/p)$ with positive first exponent. The second factor is integral and commutes with $L$, hence is a polynomial in $L$ by the cyclic basis. Thus $\bar U$ is identity plus a nilpotent. Now $L$ has $r-1$ unit factors by reduction and its determinant supplies the last. For odd $p$ each further $p$th power adds one to finite exponents once the operator is $I$ modulo $p$, by expanding $(I+pD)^p-I=p^2D$ times a factor congruent to $I$ modulo $p$. A prime-to-$p$ multiplier then contributes a unit geometric sum. ∎

- At $r=p-1$ for odd $p$, put $\Phi=f/t$. The cyclic models $\chi=\Phi$ and $\chi=\Phi-pt$ have the same determinant valuation one. The first gives zero defect, the second gives $pL^2\ne0$ since $L$ is invertible over $\mathbb Q_p$. This even size lies outside the cusp family.
- At $r=p$, $\chi=f$ gives zero, while $\chi=f-pt^{p-j}$ gives divided rank $j$ modulo $p$ for $1\le j\le p$. Indeed the divided operator is $L^{p-j}$. For the specific perturbation $L=N+p e_{r-1,0}$ in zero-based indices, $L^p=pI$ and $v(\det L)=1$. The divided operator is identity plus a nilpotent modulo $p$. All exponents are one, so the last drops from the extrapolated two. For $p=3$, replacing the first column of $C$ by $(-2,-3,0)^t$ gives the same reduction and cube $I$ by direct multiplication. The translation itself has divided rank two. There is no automatic drop at the boundary.

### 2.1. Equal Smith lists can hide a failed graph lift

Take $p=5$, $k=2$, $m=1$, $r=3$. Compare the upper shift $N$ with $L=N-5e_{2,1}$, using zero-based indices. The polynomials are $z^3$ and $z^3+5z$. Both determinants vanish and the short theorem gives $(1,1,\infty)$ for both age-five defects over $\mathbb Z_5$. But Theorem 1A gives minimum kernel sizes $1$ and $25$. In the second case $5a=0$ forces $a$ divisible by five. The choice $(a,b)=(5,0)$ attains 25.

One can see this failure in the same graph equation as the Fermat obstruction of §§4–5. Put $B_0=(f_0,f_1)$ and $D=E_{12}$. The graph of $B$ is stable under $U_1\oplus(I+L)$ exactly when $LB=BD$. For $B=B_0+5X$ the error divided by five is
$$
(0,-f_2)+NX-XD\bmod5.
$$
Define $Y$ by $Yf_0=0$, $Yf_1=e_1$, $Yf_2=e_2$ in the standard target basis $e_1,e_2$. Then $YN=DY$ and $\operatorname{tr}(Y(0,-f_2))=-1$. Cyclicity of trace kills every correction, so this residual embedding cannot lift. This is a concrete common obstruction equation for the two matrix problems.

The primary verifier checks the Smith collision and the two minima independently. It also exhausts $5^6$ correction matrices $X$ for each lift. For translation the two columns of a correction solve the residual intertwining equation with two free scalars, giving 25 lifts. For the perturbation there are none. The undivided trace residues modulo 25 are respectively 0 and 20. It enumerates columns by their actual $L$-images and counts kernel vectors by matching multiples of those columns. For $r=3$ it tests all $m$ and all $c_0,c_1\in pR_k$ at moduli 4, 9, 25, 16 and 27. It varies $c_2$ over $pR_k$ at 4 and 9 and sets it to zero elsewhere. These are 4,111 cases, including abstract small-prime tests outside the geometric range.

## 3. What trace duality can recover

**Local certificate.** Use the class and the convention of CLOUD12. Write a local exponent $e_v$ for invariant $e_v/3\bmod1$. The three nonempty local products have the following values. Other contributions vanish by the supplied local calculation.

| Original coefficients | $(e_2,e_3)$ | $v_\pi$ after normalization | lifting triples at 3 | total |
|---|---|---|---|---|
| $(5,9,10,12)$ | $(0,1)$ | 3 | 2,187 | $1/3$ |
| $(3,4,10,15)$ | $(1,0)$ | 1 | 2,187 | $1/3$ |
| $(5,9,10,36)$ | $(0,0)$ | 1 | 2,187 | $0$ |

Here is the exhaustive finite proof relative to those symbol formulas. Reorder to $(5,10,9,d)$ or $(3,15,4,10)$. For clarity, the two inputs to the local symbol are $F$ and $\Theta$. For the first family use $(\Theta,A,r,s,h,u)=(3d/2,2,-x,2x-y,2y,3z)$, and for the second use $(4,5,x,x+y,y,2z)$. With last coordinate $t$ put
$$
P=(r-u)^3-u^3+3Aush,\quad Q=A(s^3+\Theta t^3),\quad H=A^2h^3,\quad
F=(P+Q-2H)+(H-Q)\pi.
$$
At 2 run through primitive zeros modulo 8 and require $F$ to be a unit. The tame exponent is the discrete exponent of $\bar F^{-v_2(\Theta)}$ relative to $\bar\zeta_3$ in the three-element group $\mathbb F_4^\times$. The control $d=6$ needs no such unit test since $\Theta=9$ is a cube in $\mathbb Q_2$ by lifting 1 modulo 2. At 3 cubes modulo 27 depend only on coordinates modulo 9. Every primitive zero in this test has unit last coordinate. Set it to one. For $d=36$ the first two coordinates are divisible by 3, so substitute $3X,3Y$ and divide the equation by 9 to obtain $15X^3+30Y^3+z^3+4=0$. Remove the cube 27 from the evaluation polynomial.

For coefficients $(a,b,c,e)$ of the resulting equation, enumerate $x,y,z$ modulo 81 with $ax^3+by^3\equiv-cz^3-e\bmod243$. This test is independent of representatives by binomial expansion. For every retained triple at least one of $ax,by,cz$ is a unit modulo 3. The corresponding derivative has valuation one, so Hensel correction has valuation at least four and preserves the triple. With $\pi=1-\zeta_3$, $\pi^2=3\pi-3$, require $v_\pi+4\le8$ for every evaluation. Precision $81$ then suffices for its unit class modulo $\pi^4$. In the basis $\pi,\zeta_3,1+\pi^2,1+\pi^3$ the exponent for coordinates $(i,a,b,c),(j,d,e,f)$ is $2(if-cj)+ae-bd\bmod3$. The [primary verifier](verify_integral_spectral_braid.py) constructs all 54 signed unit residues modulo 9 and sums the computed symbol sets. For controls $d=4,6$ all three sums occur. Global reciprocity excludes rational points in the first two rows. In the third row $(-3,-1,-6,4)$ gives $-135-9-2160+2304=0$. A vanishing evaluation alone would not prove existence.

**Theorem 3 (finite trace realization).** Over $K=\mathbb F_3$ take $A=K^2$ with componentwise multiplication, short space $W=K(1,1)$ and scalar jump at one as in CLOUD16B. The traces satisfying finite Ax 7 are precisely $\tau(x,y)=a(x-y)$ with $a\ne0$. At $a=1$ the additive encoding $D(e_2,e_3)=(e_2,-e_3)$ induces
$$
 K^2/\ker(e_2+e_3)\ \simeq\ A/W\ \xrightarrow{\ \tau\ }\ K
 \ \longrightarrow\ (\tfrac13\mathbb Z)/\mathbb Z,\qquad j\longmapsto j/3.
$$
Here the kernel denotes the kernel of the sum functional. Vanishing is exactly membership of $D(e)$ in the short space.

**Proof.** A trace $ax+by$ gives Gram matrix $\operatorname{diag}(a,b)$. Perfection requires $ab\ne0$. The unit belongs to $W$ and $W$ is a subalgebra. For the filtration $0,W,A$ with jumps at zero and one, the bounded dual spaces are $0,W^\perp,A$ respectively, by testing the full space at degree one and $W$ at degree zero. Equality is equivalent to $a+b=0$. This proves necessity, sufficiency and the quotient formula. In particular the unweighted sum trace fails on the unit pair. The sign change is additive and is not a unital algebra map. Independently, on $(\mathbb Z/9)^2$ the ordinary sum trace pairs $3^i A$ with annihilator $3^{2-i} A$ for $0\le i\le2$, by testing each coordinate. Evaluating $3e$ against the unit and dividing by 9 gives the same value in $\mathbb Q/\mathbb Z$. This second filtration uses different conventions. ∎

**Theorem 4 (degree and primary obstructions).** Fix the two-term cochain presentation $C^\bullet=[U\xrightarrow{J}V]$ in degrees zero and one. Its obstruction is in $H^1=\operatorname{coker}J$. No degree-zero morphism from this complex to a group concentrated in degree two can produce a nonzero Brauer class, even in the derived category of abelian groups. Moreover every additive map from a finite $p$-primary group to $(\tfrac13\mathbb Z)/\mathbb Z$ is zero for $p\ne3$.

**Proof.** A chain map has no common degree on which to act. For a derived roof $C^\bullet\leftarrow Q^\bullet\to B[-2]$ the left arrow is a quasi-isomorphism. Truncate $Q$ above one, retaining the kernel of its outgoing differential in degree one. The inclusion remains a quasi-isomorphism and the map to $B[-2]$ becomes zero. For the additive assertion the image is killed by both a power of $p$ and 3, so Bézout kills it. This applies in either variable of a biadditive pairing. ∎

The cohomological Brauer class belongs to $H^2_{\rm ét}(X,\mathbb G_m)_{\rm tors}$. Evaluation, local invariants and summation yield a **value** in $\mathbb Q/\mathbb Z$. Constancy of that value proves no degree claim. Theorem 4 concerns the specified presentation and direction. Shifts, connecting maps, cup products, nonlinear encodings and additional descent data are outside it. Theorem 3 consumes the evaluated exponents and constructs no Azumaya algebra from flags.

## 4. The graph lift obstruction

**Theorem 5.** Let $R=R_2$, $K=\mathbb F_p$. Choose a lift and a complement of an invariant residual summand. In these coordinates an automorphism has blocks
$$
 G=\begin{pmatrix}A&B\\pC&D\end{pmatrix}.
$$
Every lifting summand is uniquely the graph of $pX$ for $X$ over $K$. It is invariant precisely when
$$
 \bar C+JX=0,\qquad JX=\bar D X-X\bar A.
$$
Thus $[\bar C]\in\operatorname{coker}J$ vanishes exactly for liftability, with $p^{\dim\ker J}$ solutions then. Equivalently $\operatorname{tr}(Y\bar C)=0$ for every $Y$ satisfying $Y\bar D=\bar A Y$.

**Proof.** Projection to the first summand reduces to an isomorphism, hence is invertible. The graph equation is $pC+pDX=pX(A+BpX)$ and $p^2=0$. Invertibility on the graph follows by reduction. Moving the initial lift by $pX_0$ adds $JX_0$ to the constant, preserving the class. Trace against matrix units gives a perfect pairing of opposite rectangular matrices. Cyclicity identifies the annihilator of the image with the indicated intertwiners. A subspace equals its double annihilator, proving the test. ∎

**Exact census.** For pairs $(G,L)$ with $G\in GL_2(R)$ and $L$ a stable residual line, set $M=(p^2-1)p^4$. The counts for zero, one and $p$ invariant lifts are $(p-1)M,p(p-2)M,M$. There are $p+1$ lines. For each, reduction has two nonzero diagonal entries, one arbitrary upper entry and $p^4$ lifts. Unequal diagonal entries give one solution. For equal entries the lower carry is uniform, with one of $p$ choices giving all $p$ solutions. This gives the formula. The [supplement](verify_braid_graphs.py) independently enumerates both projective charts by testing determinants, giving $(48,0,48)$ at 2 and $(1296,1944,648)$ at 3.

## 5. Fermat signs and ordered modifications

Take $q=4096$, since the orders of 2 modulo 5 and 7 are 4 and 3. The two packets are
$$
 A_-=(1,3,8,10,26,28,31,33),\qquad A_+=(1,6,11,16,21,26,28,31).
$$
For each of 24 units $t$ the sum of least residues $[ta]_{35}$ is 140 for each tuple. Counting $35\le4[2^ja]_{35}<70$ for $0\le j<12$ gives 25 and 24. The following independent integer certificate fixes the signs. In the binary quotient by $x^{12}+x^6+x^4+x+1$, powers of $x$ exhaust the 4095 nonzero words, hence the quotient is a field. Form
$$
 c_i=\sum_{0\le j<4095,\ j\equiv i\bmod35}(-1)^{\operatorname{Tr}(x^j)},\qquad G_a(X)=\sum_{i=0}^{34}c_i X^{ai}.
$$
Compute the trace by twelve successive Frobenius terms. Starting with $P=1$, update coefficient $P_i$ to $\sum_j c_j P_{i-aj}$ simultaneously modulo index 35 at each character entry. All 35 coefficients of $(1-X^5)(1-X^7)(P-\sigma q^4)$ vanish in $\mathbb Z[X]/(X^{35}-1)$ for $A_\sigma$. Neither prefactor vanishes at a primitive root. In the supplied convention $J_q=P(\zeta_{35})/q=\sigma2^{36}$, unchanged under conjugation. Thus the divided return $T=F^{12}/2^{36}$ on each supplied integral packet is $\sigma I$. Division precedes reduction.

**Corollary (framed flags).** For a free packet $M$ adjoin a trivial coordinate and use the flag $0\subset L_x=R(1,x)\subset R\oplus M$. Under $1\oplus T$ it becomes $L_{Tx}$. The first coordinate forces $L_{Tx}=L_x$ exactly when $Tx=x$. Modulo 2 both signs fix every vector. Given $\bar x$, the obstruction on the graph is $(T-I)\hat x/2\bmod2$ since $J=0$. It is $\bar x$ for the minus packet and zero for the plus packet. Hence the fixed reduction image is $\{0\}$ versus all of $M/2M$. This realizes the second Witt digits of $-1=(1,1)$ and $+1=(1,0)$ over $\mathbb F_2$. In rank one the two lifts at $\bar x=1$ are $L_1,L_3$. The minus action exchanges them and the plus action fixes both. The determinant ideal of the two successive columns is $(2)$ versus $(0)$. Each line splits, yet the distinct pair cannot simultaneously be coordinate lines since their reductions coincide. The scalar action on $M$ alone fixes every submodule. No failure of smooth lifting or of lifting the underlying free module follows.

**Order controls.** Over $\mathbb F_q$, from the zero filtration to shape $(2,1)$ with deep line $L$, a first step $(1,0)$ chooses any line $A$. If $A=L$ the second step is $(1,1)$, otherwise it is $(2,0)$ by splitting along $A,L$. This gives $q$ paths of types $(1,0),(2,0)$. Reversing these types forces the deep intermediate line to be $L$, giving one path. Conservation of weight follows by summing coordinate differences and cannot distinguish the orders. Over $R_2$ use the actual ordered transports $x\mapsto(1+p)x$ and $x\mapsto x+1$ on graph lines. Their commutator in that order translates by $p$, since $(1+p)^{-1}=1-p$. It fixes every reduced graph and no lifted graph. Two transports both congruent to identity would commute because $p^2=0$. These actions prove order sensitivity in the stated models. They give no identification of a field Hecke coefficient with a Jacobi sum.

## 6. Reproduction and limits

Run each of `verify_integral_spectral_braid.py` and `verify_braid_graphs.py` with `python3 -I -B`, `python3 -I -O -B` and `python3 -I -B -W error`. Compare raw bytes within each program. The [receipt](SWARM_LANGLANDS_KDV_BRAID_RECEIPT.md) gives both hashes and counts. The [peel](SOP27_WHY_PEEL_LANGLANDS_KDV_BRAID.md) records falsification tests. This revision retains the corrected census of board sequence 20 and supersedes its check counts and primary hashes with Theorem 1A and the equal-Smith example. The verifier's printed counts digest is separate from the hash of stdout.

The checks certify finite identities. The geometric inputs listed above remain inputs. No functor identifying these four theories, global Langlands correspondence or N2 priority follows from these results.
