# Separating symmetric pairs with a short color

This is the combinatorial input to the [two-sided representation theorem](solution.md). The starting point is the [Boolean selection lemma of the project’s progression proof](https://github.com/1337isnot1337/solved-conjectures/blob/2e510fe4f0e6c42695cad08443407c51711534df/research/deng-tidor-zhao-symmetric-progressions/coloring/proof.md#1-choosing-positions-from-one-set-at-a-time), developed in [issue 1360](https://github.com/1337isnot1337/solved-conjectures/issues/1360). We need a quantitative saving in the **exponent** of the logarithm. The two new steps below force many displacements near the largest digit scale and compare bounded scores at that scale, even with very large digits.

## Statement

Let $p$ tend to infinity through primes and $`H=H(p)\ge 2`$ be integers with $`\log H=o(\log\log p)`$. There is a coloring $`f`$ of $`\mathbb F_p`$ with at most $`(\log_2 p)^{0.997}`$ **bits** such that for every $`1\le a\lt b\le H`$, $`c\in\mathbb F_p`$ and $`v\in\mathbb F_p\setminus\{0\}`$,

```math
f(c-bv)\ne f(c+bv)
\quad\text{or}\quad
f(c-av)\ne f(c+av).
\tag{1}
```

The same assertion on $`\mathbb F_{p^e}`$ costs at most $`e(\log_2 p)^{0.997}`$ bits, by coloring the coordinates in a basis. Some coordinate of a nonzero step is nonzero, and the integer multipliers act coordinatewise.

## Selection on subsets

We recall the selection argument so the estimate is explicit. For all sufficiently large $m$, one can assign to each $`A\subseteq[m]`$ a set $`T(A)\subseteq[m]`$ of size $`O(m^{3/4})`$ satisfying

```math
 A\subseteq B,\quad |B\setminus A|\ge m^{11/12}
 \quad\Longrightarrow\quad
 (B\setminus A)\cap(T(A)\cup T(B))\ne\varnothing .
 \tag{2}
```

Here is the argument from the cited lemma. Put $`\delta=m^{-1/12}`$ and $`l=\lceil m^{2/3}\rceil`$. Fix $`\alpha+\beta=1-\delta/2`$ with both nonnegative. Sample $`\lceil (1-\alpha)^{-l}\exp(\delta l/6)\rceil`$ independent lists of $l$ uniform elements of $`[m]`$ with replacement on the left. On the right replace $`\alpha`$ by $`\beta`$. Keep separate indices even for identical lists.

For every $`|X|\le\alpha m`$ at least $`\exp(\delta l/6)/2`$ left lists can be made disjoint from $X$ simultaneously. The expected number for fixed $X$ is at least twice this, so the binomial lower tail pays for the union over $X$. At the same time for every $`|Y|\le\beta m`$ at most $`t=\lceil8m/(\delta l)\rceil`$ left lists are contained in $Y$. Indeed the mean is at most $`2\exp(-\delta l/3)`$ since $`\beta/(1-\alpha)\le 1-\delta/2`$. The probability of $t$ or more such lists is at most the $t$-th power of this mean, again sufficient. Require both conclusions with the sides exchanged as well.

Orient all edges between the two families independently and uniformly. For every $X$ choose a left list disjoint from it pointing to all right lists contained in it. For every $Y$ choose a right list disjoint from it pointing to all left lists contained in it. These choices exist for one orientation since the failure probability for each set is at most $`\exp(-2^{-t}\exp(\delta l/6)/2)`$ and $`t=o(\delta l)`$. The chosen lists cannot each lie in the opposite set, by the direction of the edge between them.

Use every $`\alpha`$ on the mesh $`\delta/4`$ between zero and $`1-\delta/2`$. For $T(A)$ collect the chosen left lists for $A$ and right lists for its complement whenever eligible. This uses $`O(l/\delta)`$ entries. For (2) use $`X=A`$, $`Y=[m]\setminus B`$ and round $`|X|/m`$ up on the mesh. Both are eligible, and one list meets the complement of $`X\cup Y`$.

## Lifting the symmetric pattern to digits

Put $`m=\lceil(\log_2 p)^{100/101}\rceil`$, $`n=\lceil m^{1/200}\rceil`$, $`D=mn`$ and $`J=(2H)!`$. Take

```math
 q=1+J\left\lceil 2^n/J\right\rceil.
```

Then $`\log_2 q=n+O(1)`$ since $`\log J=m^{o(1)}`$, and $`q^D\ge p`$. Use the ordinary representatives in $`[0,p)`$, written in base $q$ with $D$ digits, including leading zeros. First record the representative modulo $J$ and every digit modulo $J$.

Suppose both pairs in (1) have equal colors. The difference of the two outer representatives is divisible by $`2b`$. The integer progression between them in $`2b`$ steps reduces to the prescribed progression in the field, since $`2b`$ is invertible. Its interior terms lie between the endpoints, so its entries at positions $`b-a,b+a`$ are exactly the two inner representatives. At the units digit, repeat this argument modulo $q$, where $`2b`$ is again a unit. Its two outer digits differ by a multiple of $`2b`$, and the interpolated digits are between them. Subtraction of these digits and division by $q$ preserves the integer progression relation on the four positions. Iterate. The four digit vectors now have the form

```math
 U-bV,\quad U-aV,\quad U+aV,\quad U+bV
 \qquad (U,V\in\mathbb Z^D,\ V\ne0).
 \tag{3}
```

The argument uses only the outer pair to exclude wrapping. It also works for integer progressions in an interval using only the digit step.

## Many changes at one scale

Use every dyadic scale $`L=1,2,4,\ldots,2^{\lceil\log_2 q\rceil}`$. At each scale and for each digit vector $x$, choose the least $`k\in\{0,\ldots,n-1\}`$ minimizing the number of coordinates within distance $`L/(4n)`$ of a point of the grid

```math
 \frac{kL}{4n}+\frac{L}{4}\mathbb Z.
```

There are at most $`3D/n=3m`$ such coordinates, since any one coordinate is near a grid for at most three shifts. Record $k$ and a color of the word

```math
 \left(\left\lfloor4x_i/L-k/n\right\rfloor\bmod 8\right)_{i=1}^D
```

that separates distinct words at Hamming distance at most $`4m`$. A greedy coloring costs $`O(m\log m)`$ bits by the size of a ball of that radius.

In (3) let $`W=\max_i|2bV_i|`$ and choose $`L`$ with $`L/2\lt W\le L`$. The outer vectors choose the same grid. Their words are distinct since a displacement attaining $W$ changes the floor by between two and four in absolute value. More than $`4m`$ entries must therefore change. Outside the at most $`3m`$ near-grid coordinates of the first vector, a change needs a displacement of at least $`L/(4n)`$. Thus more than $m$ coordinates have at least this displacement.

## A bounded score that respects the order

Group the $D$ coordinates into $m$ consecutive blocks of length $n$. Work at every scale in defining the color. Only the scale just found is used in the comparison.

For a block $x$ use a circle of circumference $`P=8(n+1)L`$. Take the first cut $`8jL`$, $`0\le j\le n`$, whose circular distance from every entry is greater than $`2L`$. Each entry rules out at most one cut. With $`y_i`$ the representatives of $`x_i-8jL`$ in $`[0,P)`$, define the score to be the following pair in lexicographic order,

```math
 \left(j,\ \left\lfloor\frac{128H n^2}{L^2}\sum_{i=1}^n y_i^2\right\rfloor\right).
```

Use consecutive integer ranks starting at zero. At most $`K=O(Hn^6)`$ ranks are needed, independently of the scale. Record all $m$ scores at each scale.

Write $A_i$ for the common inner score in block $i$ and $B_i$ for the common outer score. At the chosen scale a cut used by both outer endpoints is safe for the inner ones. Indeed each coordinate segment has length at most $L$, and the distance from a cut is greater than $`2L`$ at both ends. The segment in the unwrapped interval between two successive copies of the cut stays more than $`2L`$ away from either copy. Consequently the first inner cut is no later than the first outer cut.

If the cuts agree, the four lifted blocks are still affine at the four positions. The mean of the two outer squared norms minus the mean of the two inner squared norms is

```math
 (b^2-a^2)\sum_{\ell\ \mathrm{in\ block}\ i} V_\ell^2 .
```

In each pair the two squared norms are in the same quantization interval, so their mean is there too. This proves $`A_i\le B_i`$. If one displacement in the block is at least $`L/(4n)`$, the displayed difference is at least $`L^2/(64H n^2)`$ since $`1-a^2/b^2\ge 1/H`$. This gives strict inequality. If the cuts differ the inequality is already strict. Whenever strict inequality holds the block step is nonzero, since identical blocks have identical scores.

## Recording a witness

At each scale, for each threshold $`1\le t\le K`$, form the subset of blocks whose score is at least $t$. Record the full digits in all blocks selected by (2) from that subset. The positions can be recovered from the recorded scores. At the chosen scale more than $`m/n`$ blocks have strict inequality. The inner threshold sets are contained in the outer ones. For some threshold the difference in their sizes exceeds

```math
 m/(nK)\ge m^{11/12},
```

where the last inequality holds eventually since $`H=m^{o(1)}`$ and $`n^7=m^{7/200+o(1)}`$. Equation (2) selects a block in this difference on at least one side. Both members of that symmetric pair record this very block, but the block step is nonzero. This contradicts equality of their colors.

Finally the initial residue information costs $`m^{1+1/200+o(1)}`$ bits. There are $`O(n)`$ scales. At one scale the grid information and scores cost $`O(m\log m)`$ bits, and the full blocks cost $`O(K m^{3/4}n\log q)`$ bits. In all, the number of bits is at most

```math
 m^{1+1/200+o(1)}+m^{3/4+9/200+o(1)}
 \le (\log_2 p)^{0.997}
```

eventually, as $`(1+1/200)100/101=201/202`$. This proves (1).
