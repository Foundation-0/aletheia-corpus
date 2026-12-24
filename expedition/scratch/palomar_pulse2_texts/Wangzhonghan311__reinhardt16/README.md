# The largest perimeter of a convex equilateral 16-gon of diameter at most one

The maximum is $16\sqrt{2-2c}$, about $3.13528788808861636639$, where
$c$ is the unique root in $(0.9808,0.9809)$ of the degree-twelve polynomial in
[the statement](Challenge.lean). [Bingane and Audet's polygon](https://arxiv.org/abs/2105.10618v4)
attains it. Every maximizer is congruent to that polygon.

The formal statement accepts sixteen distinct vertices in either cyclic
orientation, including collinear subdivisions of the boundary. Each directed
edge must support all vertices on the same weak side, consistently across the
list. Diameter means the Euclidean diameter of the filled convex hull.
The equality case matches all sixteen vertices after a cyclic shift, optional
reversal, rotation and translation. A second theorem bounds the perimeter
between consecutive multiples of $10^{-90}$.

## Mathematical context

[Ayala Hoffmann and Ayala Coppola](https://arxiv.org/abs/2611.23066v1)
proved strict local maximality of this example. The proof here compares the
candidate with every allowed competitor. [Guo and Luo](https://arxiv.org/abs/2608.08001v2)
study a related problem in which side lengths may vary. A key distinction
arises in the difference body. Along one half of its boundary, the maximizing
equilateral polygon has fifteen successive step origins on the unit circle
and one strictly inside.

The [companion preprint](https://github.com/Wangzhonghan311/reinhardt16/blob/5843daf6edfa39c8b808efa573f400c3ae302eb5/REPORT.md) explains why the total inward displacement
of any competitive polygon, scaled to the same side length, cannot exceed
that single displacement. A finite sign argument then forces the edge pattern.
A projection of the closure equation determines the remaining radii and angles.

## Reading the proof

- [Challenge.lean](Challenge.lean) states both results using Mathlib alone.
  Its two intentional proof placeholders are isolated from the proof library.
- [Solution.lean](Solution.lean) exports the full [geometric theorem](Reinhardt16/Statement.lean)
  and proves the numerical corollary from [the root bounds](Reinhardt16/Root.lean).
- [Support](Reinhardt16/Support.lean) and [Vertices](Reinhardt16/Vertices.lean)
  handle weak supporting inequalities, orientation and metric diameter.
- [Radial](Reinhardt16/Radial.lean), [Signs](Reinhardt16/Signs.lean),
  [WordCheck](Reinhardt16/WordCheck.lean), [Closure](Reinhardt16/Closure.lean)
  and [Polar](Reinhardt16/Polar.lean) give the deficit estimate, exact sign
  test and rigidity. [BinganeAudet](Reinhardt16/BinganeAudet.lean) and
  [Strict](Reinhardt16/Strict.lean) verify the explicit construction.

## Verification

Use the Lean release specified in [lean-toolchain](lean-toolchain) with the
Git revisions in [lake-manifest.json](lake-manifest.json). In a fresh checkout
run the following commands with Lake on the path.

```sh
lake exe cache get
lake --wfail --log-level=warning build
lake comparator --json
```

The last command uses Linux with `bubblewrap`. [comparator.json](comparator.json)
selects both theorems and permits only `propext`, `Classical.choice` and
`Quot.sound`. For a separate replay with the bundled con-ron checker,
run the following commands after building.

```sh
lake env leanexport Challenge -- A16.reinhardt_explicit A16.reinhardt_perimeter_bounds > .lake/challenge.ndjson
lake env leanexport Solution -- A16.reinhardt_explicit A16.reinhardt_perimeter_bounds > .lake/solution.ndjson
lake env con-ron --verified --compare .lake/challenge.ndjson .lake/solution.ndjson
```

The optional command `python3 -I -S verify.py` checks the finite arithmetic
using the Python standard library. Its [expected output](arithmetic.txt)
is separate from the Lean proofs.

## Contributions and license

Zhonghan Wang maintains the project. Codex developed the proof from an
exploratory polar reduction, wrote the Lean formalization and arithmetic
checker, drafted the accompanying account, and prepared these modules for
comparison. [formalization.yaml](formalization.yaml) records the sources,
automation and review status. All files in this snapshot are distributed under
[Apache-2.0](LICENSE). The companion preprint is hosted separately and
retains [its original license](https://github.com/Wangzhonghan311/reinhardt16/blob/5843daf6edfa39c8b808efa573f400c3ae302eb5/README.md#contributions-and-license).
