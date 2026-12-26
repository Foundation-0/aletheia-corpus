# Erdős Problem 634

[Decision procedure and quadratic bound (PDF)](paper/EP634_Angle_Classification.pdf) · [Integer criterion (PDF)](paper/EP634_Bivariate.pdf) · [Lean proofs](lean/) · [280-tile example](#a-dissection-into-280-tiles) · [Cited results](STATUS.md)

For which positive integers $N$ can a triangle be cut into exactly $N$ congruent triangles? Both shapes may vary. Reflections and T-junctions are allowed.

**Deciding whether a count occurs.** The [first paper](paper/EP634_Angle_Classification.pdf) gives a decision procedure from $N$ alone. Its main quantitative result bounds the number of pairs of shapes to test before any placement search. A vertex count gives a common angle denominator at most $33$ when a single angle label appears at least four times at the three outer corners. The [earlier observation about finite search](PRIORITY.md) and decidability by real quantifier elimination are discussed in Section 10.

**When are there infinitely many shapes?** The [classification theorem](lean/angles/EP634/FanFinal.lean) gives the same answer for tile shapes, outer triangles and pairs of shapes, up to similarity.

$$
\boxed{N=k^2\quad\text{or}\quad N=2k^2,\qquad k\in\mathbb{Z}_{>0}.}
$$

A triangular grid realizes every tile shape at $k^2$. Reflecting a right triangle across a leg and subdividing gives the second family. After removing these families, the number of candidate pairs to test for any $N$ is at most

$$
58\,387+1\,025(N+1)^2.
$$

**Testing a pair.** The [angle criterion](lean/angles/EP634/FanFinal.lean) uses a finite placement test that allows split edges. The [second proof](lean/bivariate/EP634/TwoGrid.lean) gives an equivalent Boolean test using integer arithmetic. The quadratic bound counts shapes before placement. The search can still be exponential, and these papers give no verdict for $N=2875$.

## A dissection into 280 tiles

An isosceles triangle with sides $90,90,140$ splits into 280 copies of a triangle with sides $5,6,9$.

[![The 280 triangles, colored by the direction of their shortest side.](paper/tiling_280.svg)](paper/checks/tiling_280.csv)

The two areas are $2800\sqrt{2}$ and $10\sqrt{2}$. To check that the pieces also fit, one program tests [all 39,060 pairs](paper/checks/verify.py). A second checks [208 vertical strips](paper/checks/verify_slices.py) using the same [exact coordinates](paper/checks/tiling_280.csv).

[Problem statement](https://www.erdosproblems.com/634) · [Papers and sources](paper/) · [Verification logs](lean/#verification) · [Earlier work and credits](PRIORITY.md)

Denis Paliy · AI-assisted preprints for independent review
