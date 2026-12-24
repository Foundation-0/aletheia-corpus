# The first branch count is 41

Let $T_r$ be the tree in the [original disproof](PROOF.md), with one hub and
$r$ branch centres, each carrying four leaves. For **every integer** $r\ge1$,
its subtree polynomial has a root in the open disk $|z+1/2|<1/2$ **if and
only if** $r\ge41$. In fact there is a conjugate pair there for every such
$r$. The first example in this family has 206 vertices.

This sharpens the eventual conclusion for this particular family. The
[206-vertex example in trureturing](https://github.com/the-omega-institute/trureturing/pull/34386)
already certifies the case $r=41$. We make no claim of minimality among other
trees or about the outer inequality in [Brown and Mol, Conjecture 4.2](https://arxiv.org/pdf/1810.08655#page=14).
This supplement is a written proof with a rational certificate, separate
from the Lean proofs of the original disproof.

## Boundary data

Write $w=1+z$. By splitting connected sets according to whether they contain
the hub, the polynomial is $z(a^r+rb)$, where

```math
a=1+(w-1)w^4,\qquad b=4+w^4.
```

On the closed disk $|w-1/2|\le 1/2$ we have $|w|,|w-1|\le1$, with no
simultaneous equality. Thus $a$ and $b$ have positive real part and their
principal logarithms are holomorphic on a neighbourhood of the disk.
The prefactor $z$ vanishes only on the boundary.

On the upper semicircle put $w=x+iy$, so $0\le x\le1$ and $y=\sqrt{x(1-x)}$.
Expansion with $w+\bar w=2x$ and $w\bar w=x$ gives

```math
\begin{aligned}
A&=|a|^2=1+x^2(1-x)(-31x^2+24x-2),
\\ B&=|b|^2=16+8x^2-64x^3+65x^4,
\\ C&=\Re a=1-x^2+13x^3-28x^4+16x^5,
\\ \Im a&=yE,\qquad E=x^2(16x^2-20x+5),
\\ \Im b&=4yx^2(2x-1).
\end{aligned}
```

## Exclusion through 40

The certificate below gives $A^{40}<40^2 B$ throughout the arc. At $r=1$
we have $|a|\le2<3\le|b|$. For each fixed boundary point the function
$r\log |a|-\log r-\log |b|$ is convex in $r>0$, so it is strictly negative
between these two endpoints. Conjugation gives the lower semicircle.
Rouché's theorem now gives the same number of interior zeros for $a^r+rb$
and $rb$, namely zero.

## One logarithmic equation for every larger tree

On the upper half of the disk consider

```math
g=r\log a-\log b-\log r+i\pi.
```

Any zero gives $a^r=-rb$. We show that the positively oriented boundary
maps once around zero. This handles all larger indices without assuming
that any particular polynomial root moves monotonically.

Choose the left endpoint $L$ from the table. Let $m$ be the first integer
in the indicated range. For a finite range let $s$ be its last integer.

| Range of $r$ | $L$ |
| --- | --- |
| 41 through 43 | 0.45 |
| 44 through 61 | 0.42 |
| 62 and above | 0.34 |

Follow the diameter from 0 to 1, then the upper semicircle with $x$
**decreasing** from 1 to 0.

1. On the diameter $\Im g=\pi$. On the arc from 1 to 0.70 we have
   $\Re g<0$ since $A\le1$ (the quadratic in $A-1$ is negative and
   decreasing there) and $|b|\ge3$.
2. From 0.70 to 0.48 we have $\Im g<0$. Indeed $y\ge9/20$, and the
   certificate gives $-(9/20)E>C/12$. Thus $\arg a<-\arctan(1/12)$.
   Here $|\arg b|\le x^2/3<1/4$, by $\Re b\ge3$ and $|w|^4=x^2$.
   With $t=1/12$ we have $41(t-t^3/3)>22/7+1/4$, while
   $\arctan t\ge t-t^3/3$ by integration.
3. From 0.48 to $L$ we have $\Re g>0$. The certificate gives
   $A^m>m^2 B$ and $A>((m+1)/m)^2$. Consequently $A^r/r^2$ increases
   at every integer step from $m$ onward.
4. From $L$ to 0 we have $\Im g>0$. Here $\arg b\le0$. Where $E\ge0$
   this suffices. Otherwise the certificate gives $-sE<6C$ in the finite
   ranges, so $-r\arg a\le -sE/(2C)<3<\pi$ since $y\le1/2$.
   In the infinite range $E\ge0$ everywhere on this last arc.

In particular the image avoids zero. Start at $w=1$ in the second quadrant.
The image travels through the open left, lower, right and upper half-planes
in that order, ending with the diameter back to $w=1$. The junctions are
successively in quadrants III, IV, I and II. A continuous argument on each
half-plane therefore gains exactly one turn in total. By the argument
principle $g$ has exactly one zero counted with multiplicity in the open
upper half-disk. Conjugation gives a second root of the subtree polynomial.
Other logarithm levels may contribute more roots.

## Reproducing the inequalities

Run `python3 -I -B results/brown-mol/threshold.py` from the repository root.
The [checker](threshold.py) uses 100 closed cells. To bound a polynomial
$p$ of degree $d$ on cell $[j/100,(j+1)/100]$, expand

```math
100^d(1+u)^d\,p\!\left(\frac{j+(j+1)u}{100(1+u)}\right)
=\sum_{k=0}^d h_k u^k .
```

For $u\ge0$ the value of $p$ is a convex combination of the numbers
$h_k/(100^d\binom{d}{k})$ with weights $\binom{d}{k}u^k/(1+u)^d$.
Continuity includes the right endpoint. Taking the least and greatest
of these numbers gives rigorous bounds even between grid points. For
example, the exclusion test raises the upper bound for $A$ to power 40
and compares with 1600 times the lower bound for $B$. Every comparison
uses integers or rational numbers. The four counts are 100, 22, 121 and
23, respectively, counting a cell once per applicable range in the last
two tests. [Regression tests](test_threshold.py) independently check the
boundary expansions, cell bounds and rejection of invalid certificates.
