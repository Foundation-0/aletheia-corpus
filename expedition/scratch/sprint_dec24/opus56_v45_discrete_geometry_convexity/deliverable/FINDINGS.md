# Findings

Statements in detail, the ideas of the proofs, and the limits. `README.md` lists the Lean names.

## Definitions

- A vector is a function from `{0, …, d-1}` to the rational numbers. The core type `Rat` stores normalised fractions. `rat_ordered_field` collects the field and order axioms.

- `InHull p x` says that `x` is a sum of the points `p j` with weights that are nonnegative and add up to one. `InHullOn p S x` also requires weight zero outside `S`.

- `Convex C` says that `C` contains the segment between any two of its points. In Helly's theorem the sets are arbitrary predicates with this property, not only polyhedra.

- `Elementary a b c` says that the corners are the only lattice points of the closed triangle.

- `HasCounts t I B` says that the tetrahedron `t` has nonzero volume and gives complete lists of its `I` interior and `B` boundary lattice points. Interior points have four positive weights.

## Convexity

The basis is `exists_linDep`: more vectors than coordinates are linearly dependent. The proof is Gaussian elimination, one coordinate at a time.

- **Radon.** The positive and the negative coefficients of an affine dependence give the two parts.

- **Carathéodory.** Subtracting a multiple of an affine dependence makes one weight zero and keeps the others nonnegative. This removes one point at a time.

- **Helly.** Induction on the number of sets. Radon's theorem is applied to the points that exist when one set is left out.

- **Best possible bounds.** Affine coordinates with respect to the simplex are unique (`simplex_unique`). This gives all four sharpness statements, for every `d` including zero. `radon_sharp` covers any two disjoint sets of corners, not only complementary ones.

The hypothesis of `helly` asks only about subfamilies of exactly `d + 1` different sets. This is weaker than asking about all subfamilies of size at most `d + 1`, so the theorem covers both versions.

## Linear inequalities

`farkas_complete` removes one column at a time. If the vector `y` found for the other columns fails on the first column, all data are projected along `y` so that the first column drops out. This is a pivoting proof over the rational numbers. It does not use closed cones or limits.

- `separation` and `gordan` follow by adding a row of ones.

- The linear program is: maximise `c · x` subject to `A x ≤ b` and `x ≥ 0`. The dual is: minimise `b · y` subject to `Aᵀ y ≥ c` and `y ≥ 0`.

- `strong_duality` assumes that both problems have a feasible solution. `strong_duality_bounded` assumes that the first problem is feasible and bounded, and derives a dual solution.

- `complementary_slackness` is an equivalence: feasible solutions have equal values exactly when every variable or its slack is zero.

## Lattice polygons

**Elementary triangles.** Suppose the double area `D` is at least two. Then one of the two unit vectors is not an integer combination of the edge vectors, since otherwise `D²` would divide `D`. Its remainder modulo the edges, or the reflected point, is an extra lattice point in the triangle.

**Valid polygons.** `Region bd int ts` is built by three rules.

1. A counterclockwise triangle of double area one is a region.
2. The boundary cycle may start at any of its points.
3. Two regions may be glued along a common path. They have no other vertex in common, and every triangle of one is separated by an edge line from every triangle of the other. The inner points of the path become interior points.

For every region the package proves:

| Property | Lean name |
|---|---|
| Pick's formula for the shoelace area of the boundary cycle | `Region.pick` |
| The shoelace area is the sum of the triangle areas | `Region.area_eq` |
| The number of triangles is `2 I + B - 2` | `Region.triangles` |
| No vertex is listed twice | `Region.nodup` |
| The lattice points in the closed triangles are the listed vertices, no more and no fewer | `Region.lattice_points` |
| Every triangle edge is on the boundary cycle or is shared with a triangle on its other side | `Region.edge_shared` |
| Every triangle edge at an interior point is shared, so triangles surround the point | `Region.interior_closed` |
| Two triangles have no common point that is strictly inside both | `Region.apart`, `apart_disjoint` |

`Examples.lean` applies this to a square, two right triangles, two sheared parallelograms, a square of side three, two L shapes and a U shape. The L and U shapes are not convex.

## Reeve's tetrahedra

Reeve's tetrahedra for `r = 1` and `r = 2` have the same counts and different volumes. This is enough for `no_pick_in_space`. The volume `r / 6` has no upper bound while the counts stay at `(0, 4)`.

## Planar hulls

For the proof of `hull_certificate`, take a point outside the hull of the cycle, a separating direction, and the corner that is farthest in this direction. The two edges at this corner cannot both have the point on their left. The theorem gives equality of three sets: the hull of all points, the hull of the cycle, and the intersection of the half planes.

## The checker

| Kind | Claim | Kind | Claim |
|---|---|---|---|
| 1 | Radon partition | 8 | point separated from a hull |
| 2 | no Radon partition | 9 | optimal pair for a linear program |
| 3 | point in the hull of at most `d + 1` points | 10 | elementary triangle |
| 4 | common point of half spaces, by Helly's step | 11 | triangle with an extra lattice point |
| 5 | half spaces that show Helly's bound is sharp | 12 | triangulated polygon with Pick's formula |
| 6 | solution of `A x = b`, `x ≥ 0` | 13 | Reeve's tetrahedron |
| 7 | proof that there is no such solution | 14 | convex hull in the plane |

- `check_sound` covers all kinds. `accepted_rows_valid` applies it to every accepted row of the package.

- `every_kind_used` and `every_fault_used` confirm that every kind has accepted and refused rows and that all 40 faults occur.

- The Python program confirms each accepted claim a second time without the checker. It uses basic solutions of linear systems, Fourier-Motzkin elimination, scans of all lattice points in a box, and a sorting algorithm for hulls.

## Limits

- The mathematics is classical. No literature search was made, and the attributions are from memory.

- `Region` covers polygons that can be built by gluing. That every simple lattice polygon has such a construction is a known theorem and is not proved here.

- Interior and boundary points of a `Region` are defined by the gluing rules. That they agree with interior and boundary points of the plane figure is checked by Python for the accepted polygons only.

- The triangles of a `Region` have double area one. A triangulation with larger triangles has to be refined first.

- Certificates hold integers with common denominators. Coefficient matrices and listed points are integers, so rational input has to be scaled first.

- Soundness of the checker is proved, completeness is not. Dimensions and numbers of points are capped at 12, polygons at 40 gluing steps.

- Agreement of the two checkers is confirmed for the 1656 listed rows only.

- The existence proofs use classical logic. They give no program that computes the partitions or solutions.

- `AxiomAudit.lean` imports `Lean` for the audit. The library itself imports nothing outside `Init`.
