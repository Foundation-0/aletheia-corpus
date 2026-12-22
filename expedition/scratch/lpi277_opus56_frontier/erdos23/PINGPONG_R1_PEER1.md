# Erdős 23 | Round 1 handoff

Write $x=2m/N^2$, $F=D_2/N^2$. Three results obtained below are

1. Odd girth at least seven and $x\ge2/7$ imply $F\le1/49$, sharp.
2. Odd girth at least seven implies $F\le1/44$ at every density.
3. Triangle-free and $\operatorname{tr}(A_G^5)/N^5\le(7/500)^3$ imply $F\le1/25$ at every density.

All three hold for finite graphs. The first two use the peer's layers. The last uses fractional layers.
The remaining odd-girth supremum lies in $[1/49,1/44]$. I have not established literature priority.

## Audit and an exact obstruction

The original scripts alone certify no SDP constant or comparison interval. The bisections use a floating objective threshold,
ignore residuals and count missing output as failure. Plain-cut reruns put the reciprocal near 20.95 and 21.42
at orders 5 and 6. The 23.5 benchmark comes from [Balogh, Clemen and Lidický](https://arxiv.org/abs/2103.14179).
Their density tails use 0.2486 and 0.3197. See also the [order-ten claim](https://arxiv.org/abs/2606.28041).
Here both density inputs are $x/2$. The degree switch tests $d\ge4f$.
That restriction and the nonconstant flip weights require an extremal reweighting argument.
Neither automatically survives imposing a density window. Plain cuts with both switches off are valid there
(use the original solver or the second with last argument zero).

In fact **no combination of all the implemented unconditional rows through order six can reach $93/2000$**.
`work/pp_r1_check.py` gives 38 positive integer weights on six-vertex graphs. Normalize and randomly permute.
Every moment block has positive rational elimination pivots. Every five-root conditional degree is at least
$1825023597/6493376905>4(93/2000)$. The smallest nontrivial flip threshold is
$3728561333/80150983996>93/2000$, on a path of length two plus an isolate.
Order five follows by ignoring an extra root and averaging its extensions, also for squares.
This is a feasible pseudo-distribution, with no claim of optimality.

For reproduction, fix the four roots. Let $m_i$ be pattern masses, $W_{ij}$ ordered edge masses,
$E(S)=\sum_{i,j\in S}W_{ij}$. On active patterns $S$ maximize $B=\sum m_i b_i$ with integer $b=2\beta$
and $b_i+b_j\le2$ on possible edges, including loops. Either all ones suffice, or choose a loopless $i$
with $b_i=2$, score $2m_i$ and recurse after removing its closed neighborhood.
Minimize twice the ordered monochromatic mass touching $S$ independently. The boundary contributes
$E(\mathrm{all})-E(\bar S)-E(S)$. Split $H=S$ or $S$ minus the empty pattern into $L,R$ and add
$2E(L)+2E(R)+E(S)-E(H)$. Only the empty pattern has a loop, so all others round deterministically.
Divide by $4B$. This exhausts even flips missed by local search. All-out is an identically zero column.
The unconditional run omits the fixed-density identity is $\sum W_{ij}=x\sum m_i$ for each type with unnormalized masses.
The witness requires $x=7311036139/25531037706$ on empty roots and $1524061636/5245013579$ on cycle roots.
Thus narrow density slabs exclude this witness. This alone gives no slab certificate.

## Common setup

Use vertex probability weights, discard zero weights, count edges once by products of weights.
Let $F$ be minimum monochromatic mass, $x$ twice total edge mass, $d$ weighted degree at random root $v$.
Write $D=N(v)$, $A=N(D)$ (including $v$ when nonisolated), $R$ the remainder, masses $d,a,r$.
Use $e_R,e_{AR}$ etc. for internal and crossing masses. In odd girth at least seven both $D,A$ are independent
and disjoint, since an edge in $A$ gives an odd closed walk of length five. Also $e_{DR}=0$.
By symmetry of two-step reachability, expected degree sum on $A$ is $\mathbb E[da]$, on $D$ it is $\mathbb E[d^2]$. Hence
$$\mathbb E e_R=x/2-\mathbb E[da],\qquad \mathbb E e_{AR}=\mathbb E[da-d^2].$$
Cutting off $A$ and weighted Mantel give $F\le e_R\le r^2/4$.
For Mantel, sum the endpoint degree bound $d_i+d_j\le r$ over residual edges and use Cauchy.

Maximize any stated continuous objective over weights on the given finite graph.
Removing mass $\epsilon$ at a vertex before renormalizing decreases minimum error by at most $\epsilon d/2$ for small $\epsilon$.
Indeed only old minimizers can win locally among finitely many cuts, and each has monochromatic degree at most $d/2$ by flipping that vertex.
Thus normalized $F$ has right derivative at least $2F-d/2$, and $x$ has derivative $2(x-d)$.
For triangle-free graphs the neighborhood cut alone gives $F\le x/2-\mathbb E d^2$,
so $F\le1/25$ when $x\ge2/5$ or $x\le1/10$, also when minimum degree is at least $2/5$.
Random cutting improves the sparse endpoint to $4/25$.
The derivative bound at a maximum of $F$ gives $d\ge4F$ and then $a\ge4F$ by taking any neighbor.

The precise flip argument at an unrestricted interior maximum of $F-g(x)$ is useful for debugging.
For $k=-g'(x)$ some mixture of optimal cuts has expected monochromatic degree
$h_i=2F+2k(x-d_i)$. Indeed the active gradients projected onto the simplex tangent space
have zero in their convex hull, since strict separation would improve every active cut.
The common gradient coordinate follows by averaging with the weights.
Recoloring active patterns and randomly reversing them must pay at least $\sum_i\mu_i\beta_i h_i$
on touching edges, since each old bad edge is charged at most once. This recovers the solver at $k=0$.
For odd girth seven or more use active $A,D$, opposite colors, $\beta=1$ on $A$ and zero elsewhere.
Averaging yields $\mathbb E[a((1+4k)d-4F-4kx)-d^2]\ge0$, exactly the multiplier term.
The cap $\lambda\le1/4$ keeps the lower endpoint quadratic convex. It does not control the missing sparse range.

## 1. Close the comparison with zero multiplier

For $x\ge2/7$ set $u=\min(1,21(x-2/7)/2)$, $q=(18-14u+7u^2)/63$, $g=q^2/4$.
Claim $F\le g(x)$. At a positive maximum of $F-g$ restricted to this interval define
$$k=-g'=7q(1-u)/6,\quad H=1+4k,\quad z=(q^2+4kx)/H.$$
Then $d,a\ge z$ by the derivative test. At the left endpoint only $d<z\le x$ needs testing,
so the perturbation is feasible. Also $r>q$. This removes the entire sampled sweep over $F$.
The tangent test in fit2 forces $t=0$ at zero multiplier. The tilted test in ode6 allows $t>0$. Neither scan deals with $x<2/7$.

Put $X=2/7+2u/21$, $t=u(1+u)/12$, $s=1/2-2X-q-t<0$.
The quantity $P=r^2/4+da-d/2-s(d-x)$ has nonnegative expectation.
Replace $x$ in this last term by $X\le x$ for an upper bound.
Convexity in $a$ reduces to $z,1-d-q$. At $a=z$ convexity in $d$ leaves $d=z$ or $r=q$.
On $r=q$ complete the square in $d$. The two required upper bounds are respectively
$$B=1/4-3z/2+2z^2+s(X-z),\qquad C=q^2/4+X(1/2-X-q)+t^2/4.$$
$B<0$, $C\le0$. Strict convexity and $r>q$ give the contradiction even at $u=0$.
Exact certificate below lists floors of Bernstein coefficients multiplied by $10^6$.

| polynomial | interval | coefficients after scaling and flooring |
|---|---|---|
| $H^2B$, degree 9 | $[0,1]$ | -35, -4528, -4108, -2953, -2277, -2579, -3961, -5975, -7268, -5263 |
| $C$, degree 4 | $[0,1/2]$ | 0, -284, -138, -171, -689 |
| $C$, degree 4 | $[1/2,1]$ | -689, -1207, -2211, -4006, -6599 |

The first zero is exact. For hand verification substitute $u=(l+hy)/(1+y)$ on $[l,h]$,
multiply by $(1+y)^n$ and divide coefficient $i$ by $\binom ni$.
The balanced seven-cycle blowup attains equality by averaging over one vertex from each part and deleting one join.
Two other immediate exact regimes are $x\le4/49$ by random cut and any homomorphism to $C_7$
by deleting the lightest join (geometric mean of seven adjacent products at most $1/49$).

## 2. Use the curve again on the residual graph

Maximize $F$ without density constraints and suppose $F>f=1/44$. Set $z=4f$, $c=18/25$, $b=1-c$.
Cut $D,A$ oppositely and independently orient an optimal cut of $R$.
Writing $J$ for residual minimum error in original units gives $2F\le e_{AR}+2J$.
Add $c(\mathbb E e_R-F)\ge0$ to the averaged slack. Consequently
$$0\le\mathbb E[bda-d^2+cd/2+2J-(2+c)F].$$
Always $J\le Fr^2$ by maximality. For small $r$ the residual density is at least $2f/r^2$.
Use part 1 and monotonicity for these successive intervals, whose endpoints are exact rationals.

| $r$ | $J/r^2\le G$ |
|---|---|
| $[0.3015,0.345]$ | $1/125$ |
| $[0.345,0.37]$ | $1/90$ |
| $[0.37,0.3988]$ | $1/49$ |

Here $r\ge2\sqrt F>0.3015$. For each row substitute $a=1-r-d$ and maximize over real $d$.
The resulting bound $U(r,G)=(c/2+b(1-r))^2/(4(1+b))-(2+c)f+2Gr^2$
is convex and strictly negative at both endpoints. For $r\ge0.3988$ replace $F$ by $f$ after using $J\le Fr^2$.
At fixed $d$ convexity leaves $r=0.3988$ with $U(0.3988,f)<0$, or $a=z$ since $a\ge z$.
The latter maximum is $(c/2+bz-4f(1-z))^2/(4(1-2f))+2f(1-z)^2-(2+c)f<0$.
This contradicts the display. No flip multiplier or unconditional SDP is needed.

## 3. A spectral regime inside the triangle-free gap

Let $T$ be weighted five-cycle homomorphism density, $w=T^{1/3}$. For uniform weights $T=10\#C_5/N^5$
since a repeated vertex forces a shorter odd cycle. Prove $F\le m_0+Lw$ with $m_0=13/500$, $L=1$.
Maximize $M=F-Lw$ and suppose $M>m_0$. Removing mass only decreases unnormalized $T$,
so the derivative test gives $d\ge4F-10Lw/3\ge z=4m_0$.
Neighborhood cuts give $F\le x/2-\mathbb E d^2\le1/16$, so $\tau=3w/2<z$.
If $w=0$ part 2 suffices.

Keep $D$, and assign each vertex $j$ fraction $p_{vj}=\min(1,C_{vj}/\tau)$ to $A$,
where $C_{vj}$ is common neighbor mass. Put the remainder outside $D$ in $R$.
Splitting a vertex into independent twins preserves minimum error by random rounding within each original vertex.
Triangle-freeness gives $p=0$ on $D$. Symmetry persists and $a\ge\sum_j\mu_j C_{vj}/d\ge z$ for weights $\mu$.
Now $e_{DR}\le(1-z)\tau/4$ by $C(1-p)\le\tau/4$ off $D$,
and $\mathbb E e_A\le T/(2\tau^2)$ by expanding two common neighbor counts across an edge.
Also $J\le Mr^2+Lr^{1/3}w$ by applying maximality to normalized residual weights and bounding unnormalized residual trace by $T$.

Cut off $A$, or use the independently oriented residual cut. Degree sums on $A,D$ give
$$F\le\mathbb E[d/2-da+2e_A],\qquad 2F\le\mathbb E[da-d^2+2e_{DR}+2J].$$
Indeed the costs are $e_A+e_R+e_{DR}$ and $e_A+(e_{AR}+e_{DR})/2+J$.
In the first cost an internal edge of $A$ contributes twice to its degree sum, hence the correction $2e_A$.
Sharpen the residual estimate in expectation. Write $T_R$ for the unnormalized residual trace.
For each fixed closed walk of length five, survival in $R$ requires its first vertex to avoid $D$.
Thus $\mathbb E T_R\le(1-z)T$. Since $r\le1-2z$, concavity of cube root gives
$$\mathbb E J\le M\mathbb E r^2+L\mathbb E[(rT_R)^{1/3}]\le M\mathbb E r^2+L\rho w,\qquad
\rho=9/10,\quad (1-2z)(1-z)<\rho^3.$$
Multiply the first cut inequality by $c=17/20$ and add to the second. Then
the errors are absorbed by $(1-z)3/4+4c/9<(2+c-2\rho)L$ after dividing by $w$.
Replacing $M$ by $m_0$ leaves
$$0\le\mathbb E[(1-c)da-d^2+cd/2+2m_0r^2-(2+c)m_0].$$
Convexity leaves $a=z$ or $1-d$. The first four terms have respective maxima over real $d$
$$\frac{((1-c)z+c/2-4m_0(1-z))^2}{4(1-2m_0)}+2m_0(1-z)^2,\qquad \frac{(1-c/2)^2}{4(2-c)},$$
both strictly below $(2+c)m_0$. Thus $w\le7/500$ suffices. This is a sufficient condition with no claim of threshold optimality.
