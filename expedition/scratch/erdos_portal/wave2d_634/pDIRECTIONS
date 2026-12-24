# A direction bound for six families of triangle tilings

Take coprime integers $0<e<2f$, $e\ne f$. Put
$$
 a=ef,\quad b=|f^2-e^2|,\quad c=f^2,\quad
 \eta=\operatorname{sgn}(f^2-e^2),\quad
 2\cos\delta=e/f,\quad w=\exp(-i\delta).
$$
Suppose a triangle has been tiled by $N$ congruent triangles of sides $a,b,c$. We allow both hands and arbitrary subdivisions along contacts. After rotation, directions are $\pm w^j$ with unique integer exponents. For each tile the two sides of length $a,c$ have exponents $j,j+3$. Call $j$ its lower exponent.

For $i=0,1,2$, let $H_i$ be the set of exponents of the three exterior sides congruent to $i$ modulo three. Put
$$
 E=\sum_i\frac{\max H_i-\min H_i}{3},\qquad
 T=\left\lfloor\frac{N}{2b}\right\rfloor+E ,
$$
with zero contribution for an empty set. A common shift or a reflection does not change $E$.

**Theorem.** The lower exponents can be covered by closed intervals $I$ with integer endpoints satisfying
$$
 \sum_I\widehat\nu(I)\le T,\qquad \widehat\nu(I)=1+\left\lceil\frac{\operatorname{length}(I)}{3}\right\rceil.
$$
Consequently at most $T$ distinct lower exponents occur in any one residue class. The largest and smallest exponents of **all tile edges** differ by at most $3T$. Always $E\le2$, and $E\le1$ if $e>f$.

## 1. Geometry and the exterior

The identities $w+w^{-1}=e/f$ and $\eta b=f^2-e^2$ give the two possible cyclic lists of directed sides up to sign,
$$
 A:\ (\eta b w^{j+2}, c w^j, a w^{j+3}),
 \qquad
 B:\ (\eta b w^{j+1}, a w^j,c w^{j+3}).
$$
Each sums to zero and the orientations agree by the determinants of the first two vectors. Use this common orientation on the tiles and target. The lists have opposite order of lengths and hence include both hands. The side lengths are distinct by coprimality and irrationality of the positive roots relevant to $|1-(e/f)^2|=e/f$ and $|1-(e/f)^2|=1$. Since $e/f$ is rational and nonintegral, $w$ is not a root of unity. Propagation across positive-length contacts, which connect the tiling, proves the exponent assertions.

To bound $E$, total the tile angles at the three corners of the target. They sum to $\pi$, since no straight angle fits inside a corner. Write $A,B,C$ for the multiplicities of angles opposite sides $a,b,c$ in this sum. The two vector lists give the following angles in that order.

* For $e<f$ they are $\pi-2\delta,3\delta-\pi,\pi-\delta$. Independence of $\pi,\delta$ over the rationals gives $A=2B-1$, $C=2-B$. Thus the sum of the positive coefficients of $\delta$ is $3B\le6$.
* For $e>f$ the angles are $2\delta,\pi-3\delta,\delta$. Hence $B=1$ and $2A+C=3$. The same sum is three.

The negative coefficients have the same absolute total. Each pair of exterior sides meets at a corner, so its exponent difference in absolute value equals the absolute coefficient of $\delta$ at that corner. At most one residue class is repeated. This proves both bounds on $E$.

Use [the block and component decomposition](../beta2/FIBERS.md). On every interior block join all owners of whole $a,c$ sides, including owners on the same bank. On the exterior join together all $a,c$ owners **in each class separately**. Every component still has a single class. For each component take an independent factor
$$
 C_L\times C_b,\qquad L=f+e,\quad C_n=\mathbb Z/n\mathbb Z .
$$
Use their free product. With $\rho=-e/f\bmod b$ and exponent $i+3m$ in class $i$, assign to a directed $c$ side and a directed $a$ side in direction $\sigma w^{i+3m}$ the respective increments
$$
 \sigma(1,f\rho^m),\qquad \sigma(-1,e\rho^m).
$$
All $b$ sides have zero increment. Here $\rho^2=1$ and division by $f$ is permitted. The lists close. Equality of lengths on a block implies equality of increments, by reducing modulo $b$ after dividing by $f$ and then modulo $L$. The [integration argument](../beta2/ORIENTATION.md) gives consistent labels on all true vertices. The incidence graph of labels and component cosets is a tree.

Group consecutive exterior sides of the same class cyclically. There are at most three groups, and their classes are distinct. Choose the initial vertex at a group boundary, or anywhere at a corner if there is one group. Its label is the identity. The product of the group increments is the identity, since the exterior is closed. Each group uses just one factor or has all increments zero. The free product normal form forces every group increment to be zero. Thus any exterior owner component is attached directly to the identity label. Every nonidentity label on an exterior side lies in the coset of the exterior owner of that class. This includes a side made entirely of $b$ edges if another side in the same group uses $a,c$ edges.

## 2. The exterior exceptions

Root the incidence tree at the identity label. For a component $F$ and lower exponent $j$, let $D_j$ be the endpoint measure on labels of the directed lower sides, counting arrival minus departure. At any exponent $j$ the total measure of the $a,c$ contributions is $D_j-D_{j-3}$. Interior blocks telescope, with $b$ edges contributing zero measure. For every component without exterior $a,c$ edges this proves $D_j=0$ for all $j$, by finite support. For the exterior owner of class $i$, the same argument from each end gives $D_j=0$ except possibly on
$$
 J_i^*=\{j\equiv i\bmod3:\ \min H_i\le j<\max H_i\}.
$$
Take $J_i^*$ empty if $H_i$ is empty. There are $\sum_i |J_i^*|=E$ possible exceptions in all. Count them only at the respective exterior owner components.

The lower exponents in a component without exterior joins form a progression with step three since an interior join changes the lower exponent by zero or three. At an exterior owner, insert every index of $J_i^*$ even if empty. This makes the progression contiguous. Indeed before the exterior joins each joined piece reached an exterior exponent $v\in H_i$ through a tile with lower exponent $v$ or $v-3$. These two possibilities meet or are adjacent to the inserted progression. This reasoning also covers a single exterior exponent and an empty exceptional set.

## 3. Paying for all other parts

Use the cuts of [the orientation cost proof](../beta2/AXIS_CLUSTERS.md#1-a-separate-balance-for-a-group-of-orientations). A cut in the class of $F$ between $j,j+3$ is allowed when no strict descendant has lower exponent in the open gap. Every nonempty part without an exceptional index has at least $2b$ tiles of $F$. Here are the details needed for the generalization.

All lower arcs in such a part have zero endpoint measure. At each full label $z$ of the component, use the notation $X_z,Y_z$ for the signed numbers of the two increment types $(1,f),(-1,e)$. Translate the attachment to zero. For a nonattachment label, all descendants at that label have no exterior $a,c$ sides. Their boundary calculation could now retain exterior $b$ sides. Such a side has exponent of the class of $F$, since the only possible exterior contact inside this branch is at the shared nonidentity label in an exterior owner's coset. No exterior $b$ side of $F$ itself occurs at such a label, as its exponent would have a different class. Thus the calculation of the two coefficients **outside** the class of $F$ is unchanged except for the sign $\eta$.

Specifically a descendant group of lower exponent $h$ with signed hand sums $A,B$ contributes the four consecutive coefficients in units of $b$
$$
 D=\frac{f(fA+eB)}{b},\quad \eta B,\quad \eta A,\quad
 G=\frac{f(eA+fB)}{b}.
$$
The first moment in $C_b$ gives $b\mid fA+eB$ and hence $b\mid eA+fB$. Also $D-(e/f)G=\eta A$. In the notation of (2) of the orientation cost proof the contribution for $h=j$ vanishes by the first moment. For $h=j+1$ the expression after removing $\rho^m$ is congruent to $\eta(fB+eA)$, and for $h=j+2$ to $\eta(f+e\rho)A$. Both vanish modulo $b$. In this convention the sum in (2) equals $-\eta(fX_z+eY_z)$ modulo $b$, because the physical $b$-vectors carry the sign $\eta$. The terms at $j$ and $j+3$ stay in the same part by the cut condition. Hence $fX_z+eY_z\equiv0\bmod b$ for every nonattachment label, and summation using the first moment in $F$ gives it at the attachment as well.

The [second moment and parity proof](../beta2/AXIS_CLUSTERS.md#2-the-cost-of-a-nonempty-part) now applies. In that proof use $|f-e|$ in the divisibility conclusion for $Y$, and $-\eta b$ for $e^2-f^2$ in the square identity modulo $2b$. One still has $L^2>b$ and the argument uses only the first factor of order $L$. This proves the asserted cost.

## 4. Covering the exponents

Apply [the interval induction](../beta2/AXIS_CLUSTERS.md#3-interval-induction) up each subtree with the augmented progressions of Section 2. Cut each progression at gaps missed by all child intervals. In each part with $s\ge1$ consecutive progression indices, select one child interval meeting each of its $s-1$ internal open gaps, counting any repeated selection just once. No interval can be selected in two different parts. Replace the selected intervals and the $s$ indices by their hull $I$, leaving the other intervals unchanged.

Let $l,r$ be the extensions of the hull beyond the first and last of these indices. The selected intervals meet at least $s-1+\lceil l/3\rceil+\lceil r/3\rceil$ open gaps of this class, since each interval reaching an extreme also meets an internal gap. For $s=1$ both extensions are zero. The number of such gaps met by $I'$ is at most $\lceil(\operatorname{length}(I')+2)/3\rceil\le\widehat\nu(I')$. Thus
$$
 \widehat\nu(I)=s+\lceil(l+r)/3\rceil
 \le s+\lceil l/3\rceil+\lceil r/3\rceil
 \le1+\sum_{I'\ \mathrm{selected}}\widehat\nu(I').
$$
A part containing an exceptional index uses one of the $E$ exceptions, including when it consists solely of inserted indices. Every other nonempty part pays from its own $2b$ tiles. All payments concern disjoint tiles. This proves the bound after summing over the branches at the identity.

An interval of weight $\widehat\nu$ contains at most $\widehat\nu$ indices per residue and has length at most $3(\widehat\nu-1)$. Discard intervals containing no actual lower exponent. Every uncovered gap between the remaining intervals has length at most three, since adjacent tiles in the connected positive-contact graph have lower exponents at distance at most three. With $m$ remaining intervals the span is at most $3(T-m)+3(m-1)=3T-3$. Passing to all edge exponents adds at most three. $\square$

## 5. The six target families

For the first five rows below use $e<f$, $Q=2f^2-e^2$ and $P=3f^2-e^2$. For the last row use $f<e<2f$, so $f=u,e=v$ in the double-angle notation. The middle column gives three directed side vectors summing to zero, up to the target scale, common rotation and reflection. The identities follow by $w+w^{-1}=e/f$.

| Target | Three vectors | $E$ |
|---|---|---:|
| W | $f^3,\ eQw^3,\ -fbw^4$ | 1 |
| Beta | $eP,\ f^3 w^3,\ f^3 w^{-3}$ | 2 |
| Theta | $e b,\ -f b w,\ -f b w^{-1}$ | 0 |
| Alpha | $bQ,\ bcw^2,\ bcw^{-2}$ | 0 |
| Other scalene | $c^2,\ -cQw^6,\ -bPw^4$ | 2 |
| Double-angle | $e b,\ -f b w,\ -f b w^{-1}$ | 0 |

For theta and double-angle at scale $m$, we have $N=m^2 b$. Thus the edge exponents lie in an interval of length at most $3\lfloor m^2/2\rfloor$, independently of the pair. In particular the lower exponents in any one class number at most $\lfloor m^2/2\rfloor$.

For beta at scale $M\ge2$, [the height bound](../beta2/HEIGHT_BOUND.md) gives $N/b=M^2(1+2f^2/b)\le M^2(1+2M)$. At $M=2$ the [signed descent](../beta2/DESCENT.md) gives $e/f<0.67094$, hence $N/(2b)=2+4/(1-(e/f)^2)<10$. Thus $T\le11$ and the edge exponent span is at most **33**.

For W the [necessary scale bound](EXTERNAL.md#one-undecided-scale-at-most-for-w) implies $M(f-e)\ge f$ and therefore $N/b=M^2(1+f^2/b)\le M^2(1+M)$. These bounds depend only on scale.
