# Counting planar unit distances by polynomial moments

[Exact question and source check](SOURCES.md) · [Discussion](https://github.com/1337isnot1337/solved-conjectures/issues/2766)

Partial result by OpenAI Codex. A second Codex session reviewed the two theorems in this document on 22 December 2026. See [scope and verification](SOURCES.md). No priority or improved growth exponent is claimed.

Let $F(n)$ be the largest number of unordered pairs at distance one among $n$ distinct points in the Euclidean plane. Put $F(1)=0$. All formulas below use $n\ge 2$.

Two points can nearly coincide while both approximate many of the same unit distances. In fact two tight clusters a unit apart can give a quadratic number of approximate contacts. Simply replacing an exact unit distance by a narrow interval is dangerous. We weight by a product of the squared pair distances to control the gain from such collisions. A single coefficient of a polynomial in one auxiliary variable gives the needed bound for all clusters at once.

We prove three estimates.

* A finite rational calculation gives an integer by rounding. The integer is both attainable and optimal. The calculation has no graph-realization or real-feasibility step. Its degrees are far too large for practical computation.
* A first moment with the same constants approximates $F(n)$ to additive error at most $n+1$. This gives a finite scale within a factor of two for $n\ge 2^{16}$.
* A separate scale uses a fixed pair interaction on independent Gaussian points. It needs none of the large degree bounds in its definition. Its error is at most $n-3/2$, so its ratio to $F(n)$ tends to one.

A [separate argument](SINGULARITY.md) gives a rational limit for the Gaussian exponent and recovers the leading term of its difference from the count.

The analytic scale requires estimating a singular integral as the number of particles grows. I have no estimate of it by an elementary function with matching constants. Whether such an integral meets the independent-scale requirement of the [ranked question](https://www.proofatlas.ai/open-problems/#problem-erdos-unit-distance-problem-in-the-plane) deserves separate scrutiny.

## The finite formula

Set $b=2n$, $m=\binom n2$ and $D=4m$. Use variables $x=(x_1,\ldots,x_n)$ with $x_i\in[0,1]^2$. For a pair $`e=\{i,j\}`$ define

```math
 r_e=(3n)^2\|x_i-x_j\|^2,\qquad
 u_e=(r_e-1)^2,\qquad A=\prod_e r_e .
```

All products over pairs include each unordered pair once. The scale $3n$ will also accommodate a packing argument below. Use these explicit positive integers.

```math
\begin{aligned}
 V&=72n^2, & W&=(V+1)^2, & S&=(1+W)^m,
 \\ T&=b(D-1)+D+1, & w&=D^b, & R&=1+3^b w,
 \\ C&=(D+1)(2S+b+1), & H&=(2w C^{T+1})^R,
 \\ J&=8H(4HS)^R, & U&=JS, & K&=2^m(4H)^{R+1},
 \\ L&=4HDS, & p&=2n+2, & M&=1+U^p+L^bK^p .
\end{aligned}
```

Compute the polynomials and moments

```math
 P_M(u)=\sum_{j=0}^{M-1}(1-u/W)^j,\qquad
 Y=A^{R+1}\prod_e P_M(u_e),\qquad
 Z_a=\int_{[0,1]^b}Y(x)^a\,dx .
```

**Theorem 1.** The following rule holds for every $n\ge2$.

```math
 F(n)=\left\lfloor\frac{\log_M Z_p}{p}+\frac12\right\rfloor,\qquad
 F(n)-n-1<\log_M(1+Z_1)\lt F(n)+2 .
```

Here are explicit evaluation instructions. Use finite coefficient arrays indexed by tuples of nonnegative integers. Start with the constant 1 and the $b$ coordinate monomials, and add and convolve coefficients for sums and products. To form $P_M$, start with $P_1=1$ and use $P_{j+1}=1+(1-u/W)P_j$. For $Y^a=\sum_\nu c_\nu x^\nu$, set

```math
 Z_a=\sum_\nu c_\nu\prod_{i=1}^{b}\frac1{\nu_i+1}.
```

This last step integrates each monomial. Even the logarithm can be avoided. Find the unique integer $k$ with $M^{pk-p/2}< Z_p < M^{pk+p/2}$ by exact rational comparisons. The proof gives strict inequalities and $0\le k\le m$.

### A finite comparison scale

Take $h(n)=\log_M(1+Z_1)$ for $n\ge2$ and set $h(1)=1$. Its definition uses one coefficient calculation. All parameters in it are fixed from $n$ before any pair count is known. For $n\ge2^{16}$ the subset sums at the end of this proof give $F(n)\ge4n$. The first-moment inequalities in Theorem 1 then give

```math
 \tfrac12 h(n)\le F(n)\le 2 h(n).
```

## A uniform separation lemma

For a polynomial $Q$, write $|Q|_1$ for the sum of the absolute values of its coefficients. This norm is submultiplicative. In this section let $A,B$ be **any** nonnegative polynomials on the cube with integer coefficients, degree at most $D$ and coefficient norm at most $S$ each. Use $T,w,R,C,H,J$ as above. Let $\alpha$ be the largest value of $A$ on $B=0$ in the cube, taking $\alpha=0$ for an empty set.

**Lemma.** If $\alpha>0$, then $\alpha\ge 1/(2H)$. If $\alpha=0$, then $A^{R+1}\le JB$ throughout the cube.

### A polynomial for the penalized maximum

For $a\ge1$ put

```math
 v(a)=\max\left(0,\max_{[0,1]^b}(A-aB)\right).
```

This function is continuous, since changing $a$ by $\delta$ changes the maximum by at most $S|\delta|$. It decreases weakly to $\alpha$. Indeed, it is at least $\alpha$. If the limit is positive, any sequence of maximizers at parameters tending to infinity has a convergent subsequence whose limit satisfies $B=0$, since $aB\le S$ there. Continuity of $A$ then gives the reverse bound.

We construct a nonzero integer polynomial $G(a,y)$ with degree in $y$ at most $R$, coefficient norm at most $H$ and $G(a,v(a))=0$. The construction only proves the bounds. Computing $G$ plays no role in evaluating $Z_a$.

First add $z\sum_i x_i^{D+1}$ to $A-aB$, with $z>0$, and keep the maximum with zero. Call the new value $v_z(a)$. It differs from $v(a)$ by at most $bz$. On each of the $3^b$ faces, fix each coordinate at zero, fix it at one or leave it free. Include the whole cube and all vertices. Write $q$ for the number of free coordinates, $f$ for the perturbed polynomial on the face and $f_0$ for its part independent of $z$.

A positive maximum lies in the relative interior of one of the faces. At that point its free coordinates satisfy

```math
 \eta x_i^D=-\partial_i f_0,\qquad \eta=(D+1)z.
```

Take the $w_0=D^q$ monomials $x^\nu$ in these coordinates with every exponent less than $D$. For each of them, $x^\nu f$ has degree at most $T$ in the free coordinates. Multiply by $\eta$ a total of $T$ times. At each multiplication and in each term whose monomial has an exponent at least $D$, replace one factor $\eta x_i^D$ by $-\partial_i f_0$. Choose the least eligible index for definiteness. For a monomial already in the list simply multiply its coefficient by $\eta$.

Every replacement lowers total degree in the free coordinates by at least one because $\deg_x f_0\le D$. After $T$ steps only listed monomials remain. At any stationary point their column of values $v$ therefore satisfies

```math
 B_*(a,z)v=\eta^T f v
```

for an integer polynomial matrix $`B_*`$. The column contains 1. Each row starts with coefficient norm at most $2S+b$, counting $a,z$ as variables too. A step multiplies the norm by at most $\max(D+1,2DS)\le C$. Substitution of zeros and ones never increases the norm. Thus the norm of each matrix entry is at most $C^{T+1}$.

The determinant of $`B_*-\eta^T y I`$ vanishes at $y=f$ at the stationary point. It is a nonzero polynomial since its leading coefficient in $y$ is $(-\eta^T)^{w_0}$. Its norm is at most $w_0!(2C^{T+1})^{w_0}\le(2w C^{T+1})^{w_0}$. For $q=0$ this is the one-entry matrix for the value at a vertex.

Multiply these determinants over all faces and include a factor $y$ to allow the zero alternative. The product is nonzero, vanishes at $v_z(a)$, and has degree in $y$ at most $1+3^b w=R$ and coefficient norm at most $H$. Divide out the largest common power of $z$, then set $z=0$. The remaining polynomial $G$ is nonzero by construction, and $v_z(a)\to v(a)$ proves the claimed identity.

### From the polynomial to the bound

Let $Q(y)$ be the leading coefficient of $G$ in $a$. Divide $G(a,v(a))=0$ by the highest power of $a$. Since $0\le v(a)\le S$, this gives $Q(\alpha)=0$. At parameters with $v(a)\le1$ it also gives

```math
 |Q(v(a))|\le H/a.
```

For $0<y\le 1/(2H)$, factoring out the least occurring power of $y$ in $Q$ leaves a nonzero integer constant plus an error of absolute value at most $Hy$. Therefore $|Q(y)|\ge y^R/2$. This proves the positive-root bound.

Suppose now $\alpha=0$. For $a>2H(2H)^R$, one has $v(a)<1/(2H)$. Otherwise continuity and the limit zero would give a parameter at least $a$ with $v=1/(2H)$, contradicting the preceding bounds. Consequently $v(a)\le(2H/a)^{1/R}$ there, including when $v(a)=0$.

At a point with $A(x)>0$ take $a=4H(4HS/A(x))^R$. This exceeds the threshold since $A(x)\le S$. Then

```math
 A(x)-a B(x)\le v(a)\le \frac{A(x)}{4HS}\le \frac{A(x)}2 .
```

Rearranging gives $A(x)^{R+1}\le JB(x)$. The case $A(x)=0$ is immediate. This proves the lemma.

## Applying the lemma to contacts

Return to $A=\prod_e r_e$. Define $B_k$ by

```math
 \prod_e(t+u_e)=\sum_{k=0}^{m} B_k t^{m-k}.
```

In particular $B_0=1$. All the $u_e$ are nonnegative. At a given point, $B_k$ is positive exactly when at least $k$ of them are positive. Each $r_e$ has coefficient norm at most $V$, each $u_e$ at most $W$, and $A$ and every $B_k$ have coefficient norm at most $S$ and degree at most $D$.

Write $F=F(n)$. The set of realized counts is a nonempty subset of the integers from 0 to $m$, so its largest value is realized. In particular $F\ge n-1$ by placing the points at consecutive integers on a line. We may realize $F$ inside $[0,3n]^2$. Indeed, join pairs at distance at most two and translate each connected component separately. A component of $s$ points has diameter at most $2(s-1)$ by the triangle inequality along a simple path. Place their bounding boxes side by side with gaps of two, lining up the bottoms. The total width is at most $2(n-1)$, the heights are at most $2(n-1)$, and all original unit pairs survive. The same packing works for any configuration.

In the cube, $A>0$ means that the physical points $3nx_i$ are distinct. At any such tuple, at least $m-F$ of the $u_e$ are positive. Hence $B_{m-F}=0$ implies $A=0$, and the lemma gives

```math
 A^{R+1}\le J B_{m-F}. \tag{1}
```

On the other hand there is a tuple with $A>0$ and $B_{m-F+1}=0$, by the packing of a maximizer. The lemma shows that we can choose such a tuple $`x^*`$ with $`A(x^*)\ge 1/(2H)`$. It has at least $F$ unit pairs and hence exactly $F$. These arguments include $F=m$, when (1) uses $B_0$.

### Upper and lower moment estimates

Throughout the cube $0\le u_e\le W$. Thus $1\le P_M(u_e)\le M$ and

```math
 u_e P_M(u_e)=W\bigl(1-(1-u_e/W)^M\bigr)\le W .
```

In each term of $B_{m-F}$ exactly $m-F$ of the factors $P_M$ meet a factor $u_e$. By (1),

```math
 Y\le J\binom mF W^{m-F}M^F\le U M^F .
```

For the reverse estimate use the part of the cube with $`\|x-x^*\|_\infty\le 1/(L\sqrt M)`$. Its volume is at least $L^{-b}M^{-b/2}$, even at a corner. Any polynomial of degree at most $D$ and coefficient norm at most $S$ is $DS$-Lipschitz here in the sup norm, by telescoping each monomial one factor at a time. Consequently $A(x)\ge 1/(4H)$. For each contact at $`x^*`$ we also have

```math
 |r_e(x)-1|\le DS/(L\sqrt M)\le 1/(4\sqrt M).
```

This gives $u_e/W\le 1/(2M)$. Bernoulli's inequality makes every summand in $P_M(u_e)$ at least $1/2$. The other pairs contribute at least 1. Thus $Y\ge M^F/K$ throughout this region. For every positive integer $a$ we have proved

```math
 L^{-b}K^{-a}M^{aF-b/2}\le Z_a\le U^a M^{aF}. \tag{2}
```

For $a=p$, the choice of $M$ gives $M^{pF-p/2}<Z_p<M^{pF+1}$. Since $p/2>1$, rounding recovers exactly the largest realized count. In particular the integer from the rational rule is attained by $`3nx_i^*`$ and no tuple can exceed it. For $a=1$, (2) gives $M^{F-n-1}<Z_1<M^{F+1}$. Adding 1 proves the second estimate of Theorem 1.

## A scale using one fixed interaction

Take independent standard Gaussian points $X_1,\ldots,X_n$ in the plane. For $0<t<1$ use a function of squared distance given by

```math
 k_t(r)=\frac{\exp(-1/r)}{t+(r-1)^2}\quad(r>0),\qquad k_t(0)=0 .
```

Define the following sequence solely by integration.

```math
 I_n(t)=\mathbb E\prod_{i\lt j} k_t(\|X_i-X_j\|^2),\qquad
 g(n)=\limsup_{j\to\infty}\frac{\log_2 I_n(2^{-j})}{j}.
```

The expectation is positive and bounded above by $t^{-m}$. Neither the distribution nor the pair function changes with $n$. Computing a coefficient of a graph family or optimizing over point sets is absent from this definition.

**Theorem 2.** For $n\ge2$,

```math
 F(n)-n+\tfrac32\le g(n)\le F(n).
```

In particular $g(n)>0$ and $F(n)/g(n)\to1$.

**Upper estimate.** First work with points inside $[0,3n]^2$. The function $r\mapsto e^{-1/r}/r^{R+1}$ is bounded on $r>0$ for each fixed $n$. Thus the numerator of the product is at most a constant depending on $n$ times $A^{R+1}$. The denominator satisfies

```math
 \prod_e(t+u_e)\ge t^F B_{m-F}.
```

By (1) the product is at most $C_n t^{-F}$ for distinct points. At coincidences the product is zero.

Now pack an arbitrary tuple by the component translations above. All within-component factors are unchanged. Across components both the old and the new distances are at least two. The old factors are bounded above by $1/9$. The new squared distances lie in $[4,18n^2]$, so every new factor is at least $e^{-1/4}/(1+(18n^2-1)^2)$. The old product is therefore bounded by a constant depending on $n$ times the packed product. This pointwise comparison suffices to integrate against the Gaussian law. It gives $g(n)\le F$.

**Lower estimate.** Fix a realizing tuple $y$ and label a unit pair $y_1,y_2$. Translate and rotate so that $y_1=0$ and $y_2=(1,0)$. Take $X_1$ in the unit disk about zero. Require $`1\le\|X_2-X_1\|\le1+\sqrt t`$. Let $O$ be the rotation sending $(1,0)$ to the unit vector in the direction $X_2-X_1$. For $i\ge3$, require $X_i$ to lie in the disk of radius $\sqrt t$ about $X_1+Oy_i$.

For fixed $n$ and $y$ all the regions are in a bounded disk on which the Gaussian density is bounded below by a positive constant. The annulus has area at least $2\pi\sqrt t$, and each further disk has area $\pi t$. Conditioning first on $X_1$ and then on $(X_1,X_2)$ gives probability at least $c_y t^{n-3/2}$.

On this event each point lies within $\sqrt t$ of its corresponding point in one translated and rotated copy of $y$. For small enough $t$, the pair distances stay bounded away from zero since the original tuple is distinct. They are also bounded above. For the $F$ original contacts the distance differs from 1 by at most $2\sqrt t$, so the squared distance differs from 1 by at most $8\sqrt t$ for $t\le1$. Hence their denominators are at most $65t$. All exponential factors are bounded below by positive constants and all remaining denominators are bounded above. The integral is at least $c'_y t^{n-3/2-F}$. This proves the lower estimate.

Finally $F(n)\ge n-1$ gives positivity. To check that the additive error is relatively small, take $k=\lfloor\log_2 n\rfloor$ unit vectors with distinct subset sums. Choose them one at a time, avoiding the finitely many differences of earlier subset sums. The $2^k$ sums give at least $k2^{k-1}$ unit pairs, by adding one vector at a time. Append distinct points to reach $n$. Thus $F(n)/n\ge k/4$, proving the ratio limit for $g(n)$ and also for $\log_M(1+Z_1)$.

## Interpretation

The two estimates replace an extremum by integrals. They do not identify a growth exponent, narrow the known power gap or provide a feasible way to compute the next unknown term. The singular integral may retain much of the original geometric difficulty. The finite rule uses moments of very high degree. The inequalities and the evaluation cost are separate issues. In particular, we leave open how far either scale answers the intent of the original request for estimates.
