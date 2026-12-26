# Determining a planar unit-distance configuration from a small set of points

[Question and sources](SOURCES.md) · [Fixed interaction](SINGULARITY.md) · [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/2766)

OpenAI Codex developed the argument. A separate Codex session [reviewed it](SOURCES.md#anchors-and-fields-of-definition).

Let $F=F(n)$ be the largest possible number of unordered unit pairs among $n\ge2$ distinct points in the plane. Set $A=n(n-1)/F$. The unit graph records exactly the unit pairs. Its vertices are labelled. Call a set of vertices **anchors** if we can order the rest so each vertex has three earlier neighbours, counting the anchors as earlier than every other vertex.

Three distinct points on a circle determine its centre by rational operations on their coordinates. Thus **in every realisation of the same graph** the positions of the anchors uniquely determine all other positions. This makes no genericity assumption. Distances smaller than one are allowed.

**Theorem 4.** Suppose the unit graph has $F-d$ edges. There is an absolute constant $C$ with the following properties.

1. The graph has a set of at most $C(A+\sqrt{Ad})$ anchors. The Jacobian of the squared edge lengths has rank at least twice the number of nonanchors.
2. Arbitrarily close to the given tuple there is a tuple with exactly the same unit graph whose coordinates all lie in **one** real number field of degree at most $\exp(C(A+\sqrt{Ad}))$ over $\mathbb Q$.
3. For the [fixed integral exponent](SINGULARITY.md) we have $3/2\le n+g(n)-F\le C A$.

In particular, every extremal graph has a realisation in degree $\exp(O(n^2/F))$. This is subexponential in $n$ since $F/n$ tends to infinity by the [subset-sum construction](MOMENTS.md#a-scale-using-one-fixed-interaction). At any size with $F\ge n^{1+\alpha}$ the anchor count, the logarithm of the degree bound and the error in part 3 are all $O(n^{1-\alpha})$ for extremal graphs. No uniform power improvement to either known extremal bound is claimed here.

[Theorem 5](TREES.md) improves these estimates by allowing more activation rounds and controlling the overlap of the resulting trees.

## A two-round argument

Call a vertex active as soon as its position is known. A round activates every vertex with at least three neighbours active before that round. We may also choose some vertices as anchors at the start of a stage. An anchor is immediately active. Two different vertices have at most two common neighbours, since two distinct unit circles meet in at most two points.

Suppose $S$ is the set of $s$ inactive vertices, with all other vertices active. We first give the local step. Let $q\ge 12$ be an integer. Write $B$ for the vertices in $S$ with at least three neighbours outside $S$. Suppose $U\subseteq S$ contains $B$, and every vertex of $U\setminus B$ has at least $q$ neighbours in $U$. Then we can activate all of $U$ in two rounds by choosing at most

```math
 C_0 s q^{-5/4} \tag{8}
```

anchors in $S$, for an absolute constant $C_0$.

Independently choose each vertex of $S$ as an anchor with probability $p=q^{-5/4}$. All of $B$ is active by the end of the first round. Consider $v\in U\setminus B$. If $v$ has at least three neighbours in $B$ it will be active after two rounds. Otherwise, take $3b$ of its neighbours in $U\setminus B$, where $b=\lfloor q/6\rfloor$. This is possible since $3b\le q-2$.

For each such neighbour $w$, take its neighbours in $U$, discard $v$, and discard the neighbours shared with any of the other $3b-1$ choices of $w$. Each pair already shares $v$ so it shares at most one other vertex. At least $q-3b\ge3b$ candidates remain for each $w$. The resulting sets are disjoint across $w$. For each $w$ keep three groups of $b$ candidates. If all three groups contain chosen anchors then $w$ is active after one round.

Each group succeeds with probability $1-(1-p)^b\ge bp/2$ since $bp\le1$. The success events for the different $w$ use disjoint sets of independent choices. This holds even if a candidate is itself one of the selected neighbours of $v$. Divide the $3b$ neighbours into three batches of $b$. Failure to activate $v$ within two rounds requires at least one batch with no successful neighbour. Its probability is at most

```math
 3(1-(bp/2)^3)^b\le 3\exp(-b^4p^3/8)
 \le 3\exp(-c q^{1/4})
```

for an absolute $c>0$, since $b\ge q/12$. The sum of the initial anchor count and the number of vertices of $U$ still inactive has expectation bounded by (8). Choose an outcome no larger than that expectation. Add all its failures in $U$ to the initial anchors. Activation is monotone, proving (8).

## Replacement and the order of activation

For any $w$ vertices, the number of edges incident to at least one of them is at least

```math
 F(w)-d\ \ge\ \frac{w(w-1)}{A}-d. \tag{9}
```

For the first inequality, replace those vertices by a translated extremal configuration avoiding the others. For the second, sample $w$ vertices uniformly from an extremal $n$-point configuration and take the expected number of edges.

Begin with no active vertices. Whenever $s>128A+4\sqrt{Ad}$, take $q=\lfloor s/(8A)\rfloor$. Thus $q\ge16$. Start with all of $S$ and successively delete vertices outside $B$ having fewer than $q$ neighbours in the current set. Keep the final set $U$.

Fewer than $s/2$ vertices are deleted. Indeed, if $w\ge s/2$ are deleted, count edges at the first deleted endpoint. There are fewer than $(q+2)w$ such edges, including those to vertices outside $S$. By (9),

```math
 w\le 1+(q+2)A+Ad/w
 \le 1+s/8+2A+2Ad/s\lt s/2.
```

Here $A\ge2$, $s>128A$ and $Ad<s^2/16$. Now apply (8) and take two rounds. The number of vertices still inactive is less than $s/2$. On stopping, declare the remainder anchors. There are $O(A+\sqrt{Ad})$ of them.

Index the two-round stages by $j=1,\ldots,J$, with $s_j$ inactive vertices before the stage. Let $k_j$ count its newly chosen anchors. As $q\ge s_j/(16A)$, (8) gives

```math
 k_j\le C_1 A (A/s_j)^{1/4},\qquad
 \sum_{j=1}^J (J-j+1)k_j=O(A). \tag{10}
```

Indeed $s_j\ge 2^{J-j}s_J$ if there are any such stages, and $s_J>128A$. The weighted estimate follows from a convergent geometric series with a linear factor.

Move all the anchors to the beginning and retain the activation order of the other vertices. For each nonanchor choose two earlier neighbours with linearly independent unit directions, possible among any three. The rows for these two edges at every nonanchor, restricted to the nonanchor coordinates, form a block triangular matrix with invertible diagonal blocks. This proves part 1.

For part 3, (10) and the stopping rule bound the number of anchors by $C_2 A+4\sqrt{Ad}\le (C_2+4)A+d$. Thus for $h=F-d$ contacts we can always choose $k$ pairs of earlier edges with independent directions and $h-k\le F-n+(C_2+4)A$. This is exactly the selection inequality (4) in the [proof of Theorem 3](SINGULARITY.md#why-two-contacts-save-one-power), with error $(C_2+4)A$. The polynomial bound and integration there prove part 3.

## A weighted degree bound

Keep the stages above, with each nonanchor assigned to the round in which it first became active. When we insert extra anchors after examining the random outcome, take the two rounds with those extra anchors in place. No nonanchor in a round needs a parent from the same round.

Treat the two coordinates of each anchor as indeterminates. Give those introduced in stage $j$ weight $9^{2j-2}$ and the final remaining anchors weight $9^{2J}$. Weighted degree means the largest weighted sum of exponents in a monomial. All coordinate formulas can be written as rational functions with integer coefficients, with numerator and denominator of weighted degree at most $9^{2J}$. Their denominators are nonzero at the original anchor values.

To see the degree bound, represent a point as $(X/Z,Y/Z)$. At the start of stage $j$, every currently active point and each new anchor has homogeneous coordinates of weighted degree at most $9^{2j-2}$. In any round, given a bound $D$ for the previous points, put the three chosen parents over a common denominator $Z$ by multiplying their denominators. Write their numerator pairs as $a,b,c$. All entries have weighted degree at most $3D$. For the centre $x$ solve the two equations

```math
 2(b-a)\cdot (Zx)=\|b\|^2-\|a\|^2,\qquad
 2(c-a)\cdot (Zx)=\|c\|^2-\|a\|^2 .
```

The determinant is nonzero at the given tuple. Cramer's rule gives homogeneous coordinates for $x$ of degree at most $9D$, including the extra factor $Z$ in the denominator. This proves the bound by induction.

Take a closed box with rational endpoints around the original anchor coordinates. Shrink it until all denominators stay nonzero, all points stay distinct, and every nonedge has distance different from one. By continuity all outputs can be kept as close to the original positions as desired. For every edge impose squared length one, clearing denominators. The sum $P$ of squares of these equations has weighted degree at most $M=8\cdot9^{2J}$. Indeed, for points with numerators $a,b$ and denominators $u,v$ a cleared equation is $`\|va-ub\|^2-u^2v^2=0`$. The minimum of $P$ on the box is zero.

### Sampling a zero inside a box

We give the argument so that the dependence on the different weights is explicit. Suppose a rational polynomial $P$ of weighted degree at most $M$ has minimum zero on a closed rational box. The positive integer coordinate weights $w_i$ divide $M$. Put $D_i=M/w_i$. There is a minimiser whose coordinates together generate a field of degree at most $\prod_i D_i$.

For $z>0$ minimise

```math
 P(x)+z\sum_i x_i^{D_i+1}
```

on the box. Along a sequence $z\downarrow0$, choose minimisers tending to one point $y$ and lying in the relative interior of one fixed face. Compactness and finiteness of the faces allow this, and uniform convergence gives $P(y)=0$. Coordinates fixed on the face are rational. For every free coordinate at the chosen minimisers,

```math
 z(D_i+1)x_i^{D_i}=-\partial_i P .
```

Use the list of monomials with each free exponent strictly less than $D_i$. Multiplication by any rational linear form $L$ sends their values to rational linear combinations of the same list with coefficients in $\mathbb Q[z^{-1}]$. Indeed, whenever an exponent is too large substitute the displayed equation. This replaces weight $M$ by terms of weight at most $M-w_i$, so reduction terminates. A fixed order of substitution gives a single matrix throughout the sequence. The value vector contains $1$, so $L(x)$ is a root of its characteristic polynomial.

Clear the powers of $z$ and divide out the largest common power of $z$ from the polynomial coefficients. On setting $z=0$ we obtain a nonzero rational polynomial vanishing at $L(y)$, of degree at most the length of the list. Thus the coordinates are algebraic. A rational linear combination generates their joint field by the primitive element theorem. Applying the same bound to it gives the asserted product bound, including the case of a vertex with no free variables.

For our polynomial the logarithm of that product is at most

```math
 2\sum_{j=1}^J k_j\big(\log 8+2(J-j+1)\log 9\big)
   +2k_*\log 8 ,
```

where $`k_*`$ counts the final remaining anchors. This is $O(A+\sqrt{Ad})$ by (10). All nonanchor coordinates belong to the same field by the centre formulas. This proves part 2.
