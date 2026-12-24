# Erdős Problem #352 in Lean 4

There is an absolute constant $C > 0$ such that every Lebesgue-measurable set $A \subseteq \mathbb{R}^2$
that contains no triangle of area $a > 0$ has measure at most $Ca$. In particular, Erdős Problem #352
has a positive answer: every measurable planar set of large enough measure contains the vertices of a
triangle of area 1.

Main theorems, in `Erdos352/Geometry/Euclidean/Triangle/PrescribedArea.lean`:

- `EuclideanGeometry.volume_le_of_forall_abs_triangleArea_ne`: the bound $|A| \le Ca$.
- `EuclideanGeometry.exists_triangle_of_volume_ge`: the statement `Erdos352.erdos_352` of
  [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (commit `f606af1`), whose
  `EuclideanGeometry.triangle_area` is `EuclideanGeometry.triangleArea` here (same definition, copied with
  the `ℝ²` notation from `FormalConjecturesForMathlib/Geometry/2d.lean`).

## Build

Lean `v4.35.0-rc3` and Mathlib `v4.35.0-rc3` (`c55e6e786f49`); no other dependency.

```
lake exe cache get
lake build
```

Both theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound` (`#print axioms`).

Copyright (c) 2026 Ziyang Qin. Released under the Apache 2.0 license (`LICENSE`).
