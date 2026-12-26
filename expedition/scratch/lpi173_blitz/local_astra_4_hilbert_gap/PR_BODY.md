## The last exceptional rank is 41 for the Hilbert–Book star

At rank 41 one needs 86 arms. At rank 42 one can use 87, and $2r+3$ suffices from there on. The distinction between a star and an ordinarily centred matrix matters here because minimising over the common shift produces two different denominators.

For a nonnegative integer matrix with row norms at most $D$, let $N_e(r)$ denote the minimum number of rows for which
$$
\|Ax-t\mathbf 1\|^2>2D^2\|x\|^2+e t^2
$$
on nonzero pairs. Ordinary centring uses $e=0$. The residual in [#203](https://github.com/Foundation-0/math0/pull/203) subtracts $(\mathbf1^\top Ax)^2/(n-2)$, hence uses $e=2$.

| Rank | Centred $N_0$ | Star $N_2$ |
|---|---|---|
| 1–7 | 9, 12, 14, 17, 18, 20, 22 | 11, 14, 16, 19, 20, 22, 24 |
| 8–11 | 23, 25, 26, 28 | 25, 27, 28, 29 |
| 12–14 | $2r+5$ | $2r+6$ |
| 15–16 | $2r+5$ | $2r+5$ |
| 17–19 | $2r+4$ | $2r+5$ |
| 20–36 | $2r+4$ | $2r+4$ |
| 37–41 | $2r+3$ | $2r+4$ |
| 42 onwards | $2r+3$ | $2r+3$ |

## Why the counts meet

The squared-distance block from [#212](https://github.com/Foundation-0/math0/pull/212) couples the zeroth and second moments through $8DSU$. Completing $\sum_i (x_i+4i^2 S)^2$ absorbs that coupling into the diagonal margin and a multiple of $S^2$. Two varying rows $C\pm dj$ can then correct the first moment. The remaining dense rows are constant. With three dense rows, the limiting determinant comparison reduces to $2r-12\sqrt r>3e$, which accounts for the two thresholds.

The lower certificate weights the coordinate tests and the all-ones test together. For a nonnegative row of sum $S$ and squared norm $Q$ the inequality $uQ+vS^2\le(u+v)DS$ holds whenever $u/v\ge\sqrt r$ and $v>0$. Choosing the shifts to cancel the resulting linear term excludes the entire range below each proposed minimum, including equality at the rank-36 boundary.

## Verification and scope

The study lives in `studies/hilbert-book-small-ranks-closure/`. `centered_spectrum` covers ranks 1 through 36 and `book_spectrum` covers all positive ranks. The proofs give a uniform integer energy margin and an explicit Schur certificate. The README gives the centred tail argument, the continuity step for real vectors and the application of `feasibleDim_of_rows` and `feasible_lower_bounds` from #203 to signed geometry. `signed_minimum` checks the integer consequences of those geometric lower bounds.

Run `python3 -I -B check.py` for the eight Lean 4.36.0 modules, dependency audit, kernel replays and twelve independent oracle runs. The oracle checks 80 matrices, 3,752 rows and 1,661 positive leading minors, with 320 matrix rejections and three small determinant controls. `python3 -I -B verify.py --emit` emits every matrix and its leading minors as JSON lines.
