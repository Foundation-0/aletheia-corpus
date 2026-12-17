# Products of forms on unequal grids

*Joint work with Cinna Davis, building on the [weighted Saxton–Yu theorem](https://github.com/1337isnot1337/solved-conjectures/blob/dadaaae8c4a91f953740c790566281c5850c27d4/results/saxton-yu/PROOF.md) at `dadaaae8c`.*

The weighted Saxton–Yu theorem gives a surviving squarefree coefficient. Run on unequal capacities and with some slack to spare, it also counts how many points a family of affine hyperplanes misses, how many labelled maximal permanents survive, and how small an inclusion-minimal cover of a mixed grid can be.

## Missed points and surviving minors

Let $X=\prod_j X_j$ over a field of characteristic zero, with $\lvert X_j\rvert=b_j+1\ge2$. For a nonempty family of affine forms $L_i$ with linear parts $u_i$, let $N(S)$ be the union of the supports of $u_i$ for $i\in S$. Give the forms positive integral weights $a_i$, put $D=\sum_i a_i$ and $B=\sum_j b_j$, and suppose that for an integer $c\ge0$

```math
\sum_{j\in N(S)}b_j\ge \sum_{i\in S}a_i+\lvert S\rvert-1+c
```

for each nonempty $S$. Then the number of points of $X$ missed by every $L_i$ is at least

```math
\min_{\sum e_j=D,\ 0\le e_j\le b_j}\ \prod_j(b_j+1-e_j),
```

where the exponents are integers.

Replace each variable by a sum of $b_j$ distinct variables. Even after deleting any $c$ of these slots, the theorem gives a surviving squarefree coefficient of the product of the linear parts with their multiplicities. For a choice using $e_j$ slots from coordinate $j$, it equals $\prod e_j!$ times the original coefficient at $x^e$. Thus the polynomial $\prod L_i^{a_i}$ retains degree $D$ after reduction by the monic vanishing polynomial on each $X_j$, since reducing an excessive exponent strictly lowers total degree. Let $x^e$ now denote its leading monomial in graded lexicographic order. Multiplying by all monomials $x^f$ with $0\le f_j\le b_j-e_j$ gives independent functions after reduction, since their distinct leading terms remain inside the box and interpolation in each coordinate is injective there. All of them vanish off the missed points. This is the [Alon–Füredi grid bound](https://cage.ugent.be/geometry/Files/421/AlonFuredi.pdf) applied to the surviving degree.

The same coefficient identity counts permanental minors. In the matrix with rows repeated $a_i$ times and columns repeated $b_j$ times, let $M$ count the nonzero maximal permanents by labelled column sets. Each surviving coefficient is one such permanent. Their supports evade every deletion of $c$ slots, so

```math
M\ge\max\left\{c+1,\left\lceil\binom Bc\Big/\binom{B-D}c\right\rceil\right\}.
```

Indeed one slot from each support would hit them all, and each support misses exactly $\binom{B-D}c$ deletion sets. The loss of a single slot from the hypothesis can already permit cancellation, as in the rows $(1,1),(1,-1)$ with unit weights and capacities.

### Counting the surviving sets

Let $L(B,D,0)=1$ and for $c>0$ put

```math
L(B,D,c)=\left\lceil\frac{B}{B-D}\,L(B-1,D,c-1)\right\rceil.
```

Then $M\ge L(B,D,c)$. Delete each possible first slot in turn. Each surviving $D$-set is counted $B-D$ times, and every smaller problem retains slack $c-1$. This is the Schönheim covering recursion on complements. Dropping the intermediate ceilings yields the binomial quotient, while each step increases the integer by at least one, recovering $c+1$. At $(B,D,c)=(6,2,3)$ the estimate increases from five to six.

### Two rows

For two rows of weight one, the sharp bound independent of the number of unused slots is

```math
M\ge\left\lfloor (c+2)^2/4\right\rfloor .
```

Discard zero columns and let $n\ge c+3$ be the remaining count. Of these, $x$ and $y$ meet only the first or only the second row, and $l=n-x-y$ meet both. Among the last $l$ columns, cancellation occurs exactly between opposite nonzero ratios of entries. Each pair of opposite classes gives a complete bipartite graph of vanishing pairs. Hence there are at most $l^2/4$ such pairs, by placing the two classes on opposite sides for each pair of ratios.

If $x$ or $y$ exceeds $n/2$, each of those exclusive columns pairs successfully with at least $c+1$ columns by the other singleton condition. This gives more than $(c+2)^2/4$ since $2(c+3)(c+1)>(c+2)^2$. Otherwise the total number of vanishing pairs is at most

```math
\binom{x}{2}+\binom{y}{2}+\frac{l^2}4
\le \frac{n(x+y)}4+\frac{nl}4=\frac{n^2}4 .
```

Thus $M\ge\binom n2-\lfloor n^2/4\rfloor=\lfloor(n-1)^2/4\rfloor$. Take $n=c+3$ columns $(1,\pm1)^\top$ with the two signs as equally numerous as possible. Precisely the equal-sign pairs survive, attaining the bound.

### Evaluating the product

To evaluate the missed-point bound put $r_j=b_j-e_j$. Fill $B-D$ units into the largest capacities first, saturating each before going on. Indeed, after sorting capacities in decreasing order we can sort the $r_j$ in the same order by swapping inversions. If $r_i\ge r_j>0$ and the earlier entry has room, moving one unit from $j$ to $i$ changes the product of their two factors by $r_j-r_i-1\lt0$. This proves the formula. For a general polynomial of degree $D$ the product is attained by vanishing on $e_j$ chosen levels in each coordinate.

## Minimal covers of mixed grids

Every inclusion-minimal hyperplane cover of $X$ using every coordinate has at least $\lceil B/2\rceil+1$ members. Otherwise $B\ge2m-1$ for $m$ members. With unit weights maximise $2\lvert S\rvert-\sum_{j\in N(S)}b_j$. If the maximum is at most one use $S=\varnothing$. Otherwise a maximiser is proper. Fix its coordinates at a private point of a member outside $S$, avoiding all members of $S$. If the chosen maximum exceeds one, comparing $S$ with $S\cup T$ gives $\sum_{j\in N(T)\setminus N(S)} b_j\ge2\lvert T\rvert$ for every nonempty remaining subfamily $T$. In the empty case the direct bound is $2\lvert T\rvert-1$. Either way the remaining forms on the free coordinates satisfy the hypothesis with $c=0$, so they miss a point.

This is sharp on $`\{0,1,2\}\times\{0,1\}^{2k+1}`$ for every $k\ge0$, with $k+3$ members. Use $x-y=0,1$, equality within each of the other $k$ Boolean pairs, and

```math
x+2y+\sum_{i=1}^{k}(z_i+z_i')=k+2 .
```

Avoiding the first two leaves $(x,y)=(0,1)$ or $(2,0)$, both contributing two. Each unequal pair contributes one. For a private point of either first equation use $(0,0)$ or $(1,0)$ and make all pairs unequal. A single zero pair gives a private point of its equality with the first two equations avoided. Taking all pairs unequal and $(x,y)=(0,1)$ makes the last equation necessary.

### A second lower bound

For each coordinate $j$ choose a member using it and a private point of that member. On the fibre through that point every member independent of $j$ misses the entire fibre, and each other member covers at most one of its points. Consequently the number of members is at least

```math
\max\left(\lceil B/2\rceil+1,\ 1+\max_j b_j\right).
```

This can be strictly stronger, already on four levels times two.

### Larger sharp mixed grids

For $n=2^a$ or $3\cdot2^a$ with $a\ge0$ and $n\ge2$, take one coordinate $`x\in\{0,\ldots,n-1\}`$ and $n-1$ Boolean coordinates. There are $n$ affine functions of the bits whose values permute the $n$ levels at every vertex and collectively use every bit. Start at size one with the constant zero. For size three use

```math
2-u-v,\qquad 1-u+v,\qquad 2u.
```

To double size $h$, take two copies on disjoint bits and add $hz$ to every value of the first and $h(1-z)$ to every value of the second, using one fresh bit $z$. The two ranges partition the $2h$ levels. Thus the equations $x=f_i$ give a cover in which every point belongs to exactly one member.

One can combine arbitrarily many such grids. In each factor keep all but the last equation and sum the omitted residuals $x-f_n$ into a single equation with right side zero. Avoiding all kept equations forces each residual to vanish. A private point of any kept equation is obtained by satisfying it in its own factor and choosing the omitted equation in every other factor; its residual is nonzero. Taking all omitted equations gives a private point of the sum. No coordinate disappears because the factors have disjoint variables. Each factor contributes $2(n-1)$ to $B$ and $n-1$ kept equations.

Optionally include one ternary–Boolean factor with the two kept equations $x-y=0,1$ and residual $x+2y-2$. The same argument uses $(0,0),(1,0)$ as private choices and $(0,1)$ for zero residual. This adds three to $B$ and two kept equations. The combined size is always $\lceil B/2\rceil+1$, recovering $k+3$ for the ternary factor together with $k$ factors of size two.

## Checks

[`check.py`](check.py) uses only exact integers.

- Over five capacity and weight profiles and all coefficient rows in $`\{-1,0,1\}`$ with nonnegative slack, 6,688 families, every labelled minor count meets $c+1$, the binomial quotient and the Schönheim recursion, and survives every deletion of $c$ slots. Each of the 27,136 surviving permanents equals its polarised coefficient, recovered by mixed finite differences. All 26,752 right-hand-side choices miss at least the box minimum, which agrees with the greedy evaluation.
- All 53,980 multisets of three to six columns from $`\{-1,0,1,2\}^2`$ with nonnegative slack satisfy the two-row bound, whose minimum at each slack $0,1,2,3$ is exactly $\lfloor(c+2)^2/4\rfloor$. The sign construction attains it for $c\le7$.
- The ternary family for $k\le4$, the Boolean cube family through dimension nine, the level permutations for $n=2,3,4,6,8,12$ and seven combined grids are minimal covers using every coordinate, of size $\lceil B/2\rceil+1$. On four levels times two no inclusion-minimal cover by at most three lines with integer coefficients in $[-3,3]$ uses both coordinates.

These are finite checks of the written argument, not a proof of it.
