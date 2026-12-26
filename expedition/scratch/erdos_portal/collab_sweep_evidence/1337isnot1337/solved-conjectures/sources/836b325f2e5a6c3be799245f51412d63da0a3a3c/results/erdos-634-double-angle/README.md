# A family of counterexamples to Bonfioli's double-angle conjecture

**Disproof.** An isosceles triangle of sides $`(1716,1716,3003)`$ can be tiled by 5,577 congruent triangles of sides $`(16,33,28)`$. Its scale is $`13\lt14`$ in the conjecture. The construction gives infinitely many primitive tile shapes and saves a positive fraction of the proposed threshold along a sequence of them.

**Lean status:** full. The parameterized dissection gives actual Euclidean tiles with the required sides, exact counts, full coverage and disjoint interiors. It includes both examples and the limiting scale ratio 7/4, disproving the double-angle exclusion. The general Erdős 634 problem remains open. [Lean source](../../lean/Conjectures/DoubleAngleDisproof.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#doubleangledisproof)

Written proof and [exact checks](verify.py). No independent review. [Sources and proof checks](REVIEW.md). [Tracking issue 1557](https://github.com/1337isnot1337/solved-conjectures/issues/1557).

## The conjecture

For coprime positive integers $`u\lt v\lt 2u`$, put

```math
a=u^2,\qquad b=v^2-u^2,\qquad c=uv .
```

The tile has sides $`(a,b,c)`$ opposite the angles $`(\alpha,\pi-3\alpha,2\alpha)`$, where $`\cos\alpha=v/(2u)`$. The target $`T(g)`$ has legs $`gub`$ and base $`gvb`$, so both base angles are $`\alpha`$. The area ratio is $`bg^2`$. Indeed the angle between the two legs is supplementary to $`2\alpha`$, the angle between sides $a$ and $b$ of the tile.

Vico Bonfioli conjectured that there is no such tiling for positive integral $`g\le 2v`$. See [the third conjecture in the open statements of the v6 main paper](https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_v6_main.tex#L596-L599) and [the definition of the target in the v5 supplement](https://github.com/ElVec1o/erdos634_primes_and_N200/blob/3680042ed966dd9b1ad052950b1e971fb2236e95/paper/erdos634_v5_supplement.tex#L19-L27). Reflections and vertices on the interiors of other tile edges are allowed.

The question concerns the specified tile and target. We do not claim that any numerical count here was previously unknown for other shapes. The full classification of counts in [Erdős Problem 634](https://www.erdosproblems.com/634) remains outside the result.

## The family

For every such pair with $`b>c`$, set

```math
q=\left\lceil\frac{u(v-u)}{v}\right\rceil,
\qquad y=uq,\qquad z=vq .
```

**Theorem.** The target admits a tiling at scale

```math
g=v+u+q=2v-\left\lfloor\frac{(v-u)^2}{v}\right\rfloor .
```

In particular $`g\le2v`$. Taking $`v=2u-1`$ for $`u\ge3`$ gives coprime pairs with $`b-c=u^2-3u+1>0`$ and $`g/v\to7/4`$. This yields infinitely many examples strictly below the proposed cutoff.

| u | v | q | Tile sides | g | 2v | Target sides | Tiles |
|---:|---:|---:|:---|---:|---:|:---|---:|
| 3 | 5 | 2 | 9, 16, 15 | 10 | 10 | 480, 480, 800 | 1,600 |
| 4 | 7 | 2 | 16, 33, 28 | 13 | 14 | 1716, 1716, 3003 | 5,577 |

![The seven similar triangles and three parallelograms in the first example, followed by all 1,600 tiles](dissection.svg)

## The dissection

Take unit vectors $E$ and $W$ at angle $`\alpha`$, with $W$ counterclockwise from $E$. Write $`(x,t)=xE+tW`$. Set $`J=(v/u,-1)`$. The squared norm and two useful identities are

```math
\|(x,t)\|^2=x^2+\frac vu xt+t^2,\qquad
a+b=v^2,\qquad c^2=a(a+b).
```

Thus $J$ is also a unit vector, making angle $`\alpha`$ with $E$ and $`2\alpha`$ with $W$. Use the following points.

```math
\begin{aligned}
O&=(0,0),& M&=-zbE,& A&=M-bcW,
\\ S&=bcJ,& B&=S+bcE,& Y&=abW,
\\ C&=Y-ybJ,& P&=-a^2 E,& Q&=P-bcW,
\\ R&=Q+b^2 E,& V&=a^2 J,& X&=V+bcE,
\\ Z&=ayW,& L&=Z-ybJ .
\end{aligned}
```

The target is $ABC$. In fact $`B-A=gvbE`$, $`C-A=gubW`$ and $`B-C=gubJ`$, by $`a+c+y=gu`$ and $`v^2+c+z=gv`$.

### Seven similar triangles

Use the following seven triangles. Each row gives the lengths of the three sides in cyclic order starting with the first two vertices in the name.

| Triangle | First side | Second side | Third side | Scale |
|:---|:---|:---|:---|:---|
| OPR | $`a^2`$ | $`ab`$ | $`ac`$ | $a$ |
| PQR | $`bc`$ | $`b^2`$ | $`ab`$ | $b$ |
| ORS | $`ac`$ | $`c^2`$ | $`bc`$ | $c$ |
| OVY | $`a^2`$ | $`ac`$ | $`ab`$ | $a$ |
| VXY | $`bc`$ | $`c^2`$ | $`ac`$ | $c$ |
| OZL | $`ay`$ | $`by`$ | $`cy`$ | $y$ |
| OLM | $`az`$ | $`cz`$ | $`bz`$ | $z$ |

To check the table, $`\|bE-cW\|=\|aE-cW\|=a`$. We have $`R=(b^2-a^2,-bc)`$, so

```math
\|R\|^2=(b^2-a^2)^2+b^2c^2-\frac vu (b^2-a^2)bc
=a^2c^2.
```

Also $`V-Y=c(aE-cW)`$, $`X-Y=c^2J`$, $`L=z(-bE+cW)`$ and $`az=cy`$. The remaining lengths follow by subtraction along unit directions. An integer scale $s$ gives $`s^2`$ congruent tiles by the usual subdivision parallel to the sides.

### Three parallelograms

The choice of $q$ makes $`z-c+a\ge0`$. Also $`q\le v-u`$, hence $`y\le c-a\lt b`$. Use these parallelograms in the indicated cyclic orders.

| Parallelogram | Two generating sides from the first vertex |
|:---|:---|
| AQPM | $`(zb-a^2)E`$ and $`bcW`$ |
| VSBX | $`(bc-a^2)J`$ and $`bcE`$ |
| ZYCL | $`a(b-y)W`$ and $`-ybJ`$ |

For the first two, the angle between the indicated directions is $`\alpha`$. A parallelogram of side lengths $b$ and $c$ at this angle splits into two tiles along the diagonal of length $a$. The long common length $`bc`$ allows either orientation of this grid. The other two lengths are

```math
\begin{aligned}
zb-a^2 &=(z-c+a)b+(b-c)c,
\\ bc-a^2 &=ab+(b-c)c .
\end{aligned}
```

All coefficients are nonnegative integers. For each summand $`kb`$ make a grid of $k$ by $b$ cells with side lengths $b$ and $c$. For a summand $`kc`$ take $k$ by $c$ cells with the side lengths exchanged.

For the last parallelogram start at $L$, using positive directions $W$ and $J$. Their angle is $`2\alpha`$, so use $`b-y`$ by $y$ cells of sides $a$ and $b$, each split across its diagonal of length $c$.

### Why the pieces fit

The coordinates put $`A,Q,R,S,B`$ in that order on the base, $`B,X,Y,C`$ on the right leg and $`C,L,M,A`$ on the left leg. The three interior segments have orders $`M,P,O`$, $`O,V,S`$ and $`O,Z,Y`$. For instance the two differences that place $P$ and $V$ strictly inside their segments are exactly the two positive widths computed above. The order of $Z$ follows from $`0\lt y\lt b`$.

Each of the ten cyclic lists in the tables is counterclockwise, directly by the determinant in the $`(E,W)`$ basis. Sum their oriented boundaries, subdividing at the listed points. The first three triangles give $OPQS$, the next two give $OVXY$, and the last two give $OZLM$. Adding $AQPM$, $VSBX$ and $ZYCL$ cancels every internal segment and leaves $ABC$.

At any point off these finitely many segments, the winding number of the sum counts the pieces containing it. It is one inside the target and zero outside. Thus the interiors are disjoint, and taking closures gives the whole target. This proves the theorem.

## Verification

The [integer checker](verify.py) expands all triangles and grids in both examples. It verifies the target and tile lengths, containment, disjoint interiors and exact total area independently of the boundary argument. The general construction above needs no search.
