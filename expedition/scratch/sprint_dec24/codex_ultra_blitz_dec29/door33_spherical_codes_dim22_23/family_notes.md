# Analytic constructions and controls

[`families.py`](families.py) builds the coordinates from integers and rational numbers. Each function returns rows $r$ and positive weights $w$. The Cartesian coordinate in column $j$ is $r_j\sqrt{w_j}$. Divide each row by its own norm for the unit sphere. The following formulas suppress a common positive scale.

## One binary code, two designs

Multiply all binary polynomials of degree below 12 by $1+x+x^5+x^6+x^7+x^9+x^{11}$ over $\mathbf F_2$ and append even parity. This is the reciprocal-generator convention in [Bazlov's notes, p. 102](https://personalpages.manchester.ac.uk/staff/yuri.bazlov/code/notes/lecnotes.pdf#page=102). The weight-eight supports through the parity bit give 253 heptads on 23 letters after deleting that bit. Restrict to those containing letter 23 and delete that letter too, giving 77 hexads of $S(3,6,22)$. Two different heptads meet in 1 or 3 letters and two different hexads in 0 or 2. These facts also follow by enumerating all 4096 messages.

For a vector $x$ on $m$ letters put $P x=x-(\sum_j x_j)\mathbf1/m$. We store $P x$ in the orthogonal basis with $k$ initial ones followed by $-k$ and then zeros, $1\le k<m$. The integer coordinates $\sum_{j\le k}x_j-kx_{k+1}$ with weights $L/[k(k+1)]$ represent $\sqrt L P x$ in orthonormal coordinates, where $L=\mathrm{lcm}(1,\dots,m)$. Letter permutations preserve the metric after this change of basis.

- **Witt design.** Use $11P\mathbf1_B$ for each hexad $B$. The squared norm is 528 and the inner products are $121|B\cap C|-198$. Normalized values are $-3/8,1/12$. The Gram matrix is $(22I-11A+2J)/24$ for hexad disjointness matrix $A$. Each letter occurs 21 times and a pair occurs 5 times, so the centered incidence matrix has 21 equal nonzero singular values. This is the $-6$ eigenspace embedding of the disjointness graph.
- **Higman–Sims.** Adjoin an axis of weight $22/5$. Use $(11P\mathbf1_B,1)$, $(-22Pe_i,-4)$, and $(0,11)$. The 100 squared norms are $2662/5$. Normalized products on adjacent pairs are $-4/11$, with adjacency given by disjoint hexads, incident letter and hexad, or the distinguished vertex and any letter. The other products are $1/11$. The Gram matrix $(10I-5A+J)/11$ selects the $-8$ eigenspace. The design permutations act on the letters and hexads and the full graph automorphism group preserves the Gram matrix.
- **Polar additions.** For either base, adjoin a perpendicular coordinate of weight equal to its common squared norm. Adding one pole or both signs gives new pair values 0 or $-1$, leaving the positive maximum unchanged.
- **Equiangular lines.** In the 23-letter model adjoin an axis of weight $3/23$ to the centered subspace. The rows are $(P\mathbf1_H,1)$ and $(2Pe_i,-3)$ for the 253 heptads and 23 letters. All norms squared are 5. The unnormalized products are $|H\cap H'|-2$, $2\mathbf1_H(i)-1$ and $1$ on the three pair types. Taking both signs yields 552 points with maximum $1/5$. The heptad-design permutations act by isometries in both versions.

## Rational latitude optimization

The [MIT data archive](https://dspace.mit.edu/handle/1721.1/153543) and the [live table](https://spherical-codes.org/) are the references for the incumbents. We used the public [80-point coordinates](https://spherical-codes.org/coordinates/22/80) and [103-point coordinates](https://spherical-codes.org/coordinates/23/103) to identify possible orbit splits from their approximate Gram patterns. The corresponding [80-point pin](prior_art/families/22_80.metadata) and [103-point pin](prior_art/families/23_103.metadata) give the source, UTC retrieval time and digest. Neither downloaded point set is required by the generator.

Scale a base to unit norm and write its maximum product as $t_0$. In the following formulas a base point $x$ becomes $(cx,-h)$, where
$$c=\frac{1-u^2}{1+u^2},\qquad h=\frac{2u}{1+u^2}.$$
Take new points $(aD,b)$ with transverse direction $D$ in the same units as the base, $V=\|D\|^2$, and
$$a=\frac{2v}{1+Vv^2},\qquad b=\frac{1-Vv^2}{1+Vv^2}.$$
A southern pole is optional. The maximum within the base is $t_0+(1-t_0)h^2$. Each new point sees a largest base contact $acp-bh$, where $p=\max_x D\cdot x$. Between two additions the product is $a_i a_j D_i\cdot D_j+b_i b_j$. A southern pole has products $h$ and $-b$.

The code brackets the indicated root with 60 exact bisection steps, then permits $10^{-17}$ above the upper endpoint. For this threshold, choose the largest dyadic $u$ of denominator $2^{64}$ allowed by the base contact on $[0,1/4]$. For each added direction choose the largest dyadic $v$ of the same denominator allowed by the base cross-contact. On the searched intervals $a$ increases and $b$ decreases with $v$, so cross-contact increases. Added-point contacts are checked separately. Denominators are cleared by row. This is a restricted feasibility search with a known target. It establishes no global optimality.

| Function | Base | Extras | Published polynomial | Root interval |
| --- | --- | --- | --- | --- |
| `witt80()` | 77 | pole and two opposite transverse directions | $550t^3-410t^2+66t-3$ | $(1/12,1/11)$ |
| `hs103()` | 100 | pole and two opposite transverse directions | $67t^2-38t+3$ | $(1/11,1/10)$ |
| `hs106()` | 100 | six transverse directions of a regular simplex | $2175t^2+210t-49$ | $(1/10,1/9)$ |

For the 80-point construction take $D=22Pe_1/\sqrt{528}$, with $V=7/8$. The two signs have $p=1/3$ and $1/8$, giving two different upper heights. For the Higman–Sims lifts, choose a heptad $H$ avoiding letter 23. In the same weighted coordinates as the Higman–Sims rows use
$$D_H=(-11P(2\mathbf1_H-\mathbf1),5)/\sqrt{2662/5}.$$
Then $V=50/11$ and the 100 mixed products are 50 each of $\pm 5/11$. Indeed the hexad factor is $(5/11)(2-|H\cap B|)$. The pole and the two signs of $D_H$ give the three latitudes for 103 points. For 106 points take the six signed heptads specified in the generator. Their pairwise transverse products are $-V/5$, since $(D_H\cdot D_K)/V=(|H\cap K|-2)/5$ before signing.

At simultaneous contact $t$ in the Higman–Sims cases, $h^2=(11t-1)/10$. For 103 points $b^2=(1+t)/2$, giving $t=(1-t)/\sqrt{40}-hb$. For 106 points $b^2=(1+5t)/6$, giving $t=(1-t)/\sqrt{24}-hb$. Squaring and cancelling $1-t$ yields the two quadratic equations shown above. The rationalized rows lie slightly above the respective algebraic incumbents, even though they beat the upward-rounded decimal strings. The same rounding caveat applies to the 80-point construction.

## Two Leech sections

In the integer model of squared minimum 32, enumerate signed $(4,4,0^{22})$, eight $\pm2$ on a Golay octad with even minus parity, and a permutation of $(-3,1^{23})$ with sign flips on a Golay word. See [Wilson's notes](https://webspace.maths.qmul.ac.uk/r.a.wilson/talks_files/Leech.pdf#page=3) and the [description of the two sections](https://mathworld.wolfram.com/LeechLattice.html). On $x_1+x_2=s$, replacing the first pair by $x_1-s/2$ with weight 2 represents the translated section isometrically. The complete shells are generation pools. Only the exported caps require all-pairs verification.

| Section | Pool | Retained cap | Translation subtracted after sectioning | Squared norm counts |
| --- | --- | --- | --- | --- |
| $s=0$, laminated $\Lambda_{23}$ | 93,150 | $x_3+x_4+x_5\ge 6$ | $2(e_3+e_4+e_5)$ | 200 at 20, 3 at 12 |
| $s=4$, shorter Leech | 4,600 | $x_3+x_4+x_5+x_6\ge 4$ | $e_3+e_4+e_5+e_6$ | 280 at 20, 16 at 16 |

Both caps have maximum $1/5$ after normalization. To see the upper bound, the squared distance before normalization is at least 32, while both vector lengths are at most $\sqrt{20}$. The cosine bound $(r^2+s^2-32)/(2rs)$ increases in each length in this range, reaching $1/5$. These are controls and yield no table improvement.
