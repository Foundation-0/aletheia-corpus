# Conway–99 two-cross-edge triangle-pair lower bound

In a strongly regular graph with parameters $`(99,14,1,2)`$, write $g$ for the number of induced $`3\times3`$ rook grids and $n$ for the number of unordered pairs of disjoint triangles joined by exactly two edges. The four linked notes establish

```math
n\ge 1224,
```

with equality requiring $`g=95`$. Combining this with [Reimbayev’s order-six count](https://arxiv.org/pdf/2508.03377v2#page=6) and the opposite-side square identity $`4158=n+3P`$ gives **at least 210,510 induced hexagons and at most 978 triangular prisms**. This improves [Cinna Davis’s 1,188 bound](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/grids-and-triangles/grid_intersections.md) and [Maciejewski’s earlier SAT bound of 495](https://certxiv.org/abs/certxiv%3A2611.00004). Existence and attainability remain open; there is no Lean verification.

## Progression of bounds

- [Degree-sensitive crossing count](PROOF.md) (`n >= 1,206`): two crossing witnesses for the same opposite sides use distinct grids through each side, yielding $`2n\ge 54g-2871`$.
- [Red-line charging](REFINEMENT.md) (`n >= 1,209`): marking degree-one columns in grids with at least two red rows yields $`12n\ge 369g-21285`$.
- [Equality exclusion](ENDPOINT.md) (`n >= 1,212`): eliminates the $`g=97`$ equality profiles and applies $`3\mid n`$.
- [Stronger crossing and inactive-fiber bound](CROSSINGS.md) (`n >= 1,224`): pairs fiber-inactivity exceptions with double-unit credits at single-red centers, yielding $`50n\ge 954g-30294`$ and equality only at $`g=95`$.

## Reproduction

Run from the repository root (requires Python 3.12+ and a C++20 compiler):

```sh
python3 docs/conway-99-crossings/check_all.py
```

The driver executes [verify_base.py](verify_base.py), [refinement.py](refinement.py), [crossings.py](crossings.py), and compiles and runs [check_labeled.cpp](check_labeled.cpp), which exhaustively checks all $`2^{21}=2{,}097{,}152`$ labeled seven-vertex graphs (`1,142,968` without degree five), reproducing the sole geometrically excluded profile `0044444` (`21` labelings, slack `-4`) and the four equality profiles (`1111226`: `105`, `1112236`: `420`, `1122246`: `420`, `2222266`: `21`). The finite checks verify the local inequalities and arithmetic; the geometric and double-counting steps are written arguments.
