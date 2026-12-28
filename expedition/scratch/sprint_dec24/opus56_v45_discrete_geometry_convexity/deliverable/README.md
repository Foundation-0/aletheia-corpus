# Convex sets, linear inequalities and lattice polygons

This package proves classical theorems of discrete geometry in Lean 4. They say when a point is a mixture of other points, when a system of linear inequalities has a solution, and how the area of a polygon with whole number corners follows from counting points. All numbers are integers or exact fractions. It uses only the Lean core library, with no other packages.

A separate Python program checks the same certificates and recomputes small cases with other methods.

## What is proved

The first eleven rows hold for every dimension `d` and every number of points, rows or columns.

| Statement | Lean name |
|---|---|
| More than `d + 1` points are affinely dependent; the `d + 1` corners of the simplex are not | `exists_affDep`, `affDep_sharp` |
| `d + 2` points split into two parts whose convex hulls meet (Radon) | `radon` |
| The corners of the simplex have no such split | `radon_sharp` |
| A point of a convex hull is in the hull of at most `d + 1` of the points (Carathéodory) | `caratheodory` |
| The barycentre of the simplex is in no hull of `d` or fewer corners | `caratheodory_sharp` |
| Convex sets of which every `d + 1` meet have a common point (Helly) | `helly` |
| The `d + 1` facets of the simplex: every `d` of them meet, all together do not | `helly_sharp`, `helly_sharp_subfamily` |
| Either `A x = b` has a solution `x ≥ 0`, or some `y` has `Aᵀ y ≥ 0` and `b · y < 0`, never both (Farkas) | `farkas_complete`, `farkas_exclusive`, `farkas` |
| A point is outside a convex hull exactly when a rational hyperplane separates it strictly | `separation` |
| Either some `y` is positive on all given vectors, or a mixture of them is zero (Gordan) | `gordan` |
| Weak duality, complementary slackness and strong duality of linear programs | `weak_duality`, `complementary_slackness`, `strong_duality`, `strong_duality_bounded` |
| A lattice triangle has no lattice points besides its corners exactly when its double area is one | `elementary_iff` |
| Double area `= 2 I + B - 2` for every valid triangulated lattice polygon (Pick) | `Region.pick` |
| Reeve's tetrahedron has `I = 0`, `B = 4` and six-fold volume `r`, for every `r ≥ 1` | `reeve_counts`, `vol6_reeve` |
| No function of `I` and `B` gives the volume of lattice tetrahedra | `no_pick_in_space` |
| A cycle of left turns with all points on the left of its edges is the convex hull | `hull_certificate` |

All names live in the namespace `DiscreteGeometryConvexity`. `I` counts interior and `B` counts boundary lattice points. `FINDINGS.md` has the exact definitions, the proof ideas and the limits.

## Certificates

A certificate is a list of integers that makes a claim, for example an optimal solution of a linear program together with a solution of the dual problem. There are 14 kinds. The checker accepts a certificate or names one of 40 faults. The theorem `check_sound` turns every accepted certificate into a true statement about hulls, systems or polygons.

The checker exists twice, in Lean and in Python. They were compared on 228 stored certificates and 1428 random changes of them. Every verdict and every fault code agrees, and the Lean kernel confirms this in the theorem `parity`.

## Reproduce

You need the Lean version named in `lean-toolchain`, the program `leanchecker`, and Python 3.10 or later.

```sh
lake build --wfail
lake env leanchecker --fresh -v DiscreteGeometryConvexity
lake env lean NegativeControls.lean
lake env lean AxiomAudit.lean | diff - axiom_audit.txt
lake env lean PrintVerdicts.lean | diff - lean_verdicts.txt
python3 -I -B src/verify_package.py | diff - verifier_receipt.txt
sha256sum -c SHA256SUMS
```

The build takes about 20 seconds on a desktop machine, `leanchecker` about a minute, and the Python program about two seconds. A run without output from `NegativeControls.lean` means that Lean refused all twelve false claims in it and accepted the proofs that they are false.

## Files

| Path | Content |
|---|---|
| `DiscreteGeometryConvexity/Sum.lean` | field and order axioms of the rational numbers, sums, dot products |
| `DiscreteGeometryConvexity/Convex.lean` | affine dependence, Radon, Carathéodory, Helly, and why each bound is best possible |
| `DiscreteGeometryConvexity/Duality.lean` | Farkas, separation, Gordan, linear programs |
| `DiscreteGeometryConvexity/Lattice.lean` | signed areas, elementary triangles, Reeve's tetrahedra, hulls in the plane |
| `DiscreteGeometryConvexity/Pick.lean` | triangulated polygons and Pick's theorem |
| `DiscreteGeometryConvexity/Checker.lean`, `Soundness.lean` | the checker, and the proof that it is sound |
| `DiscreteGeometryConvexity/Examples.lean` | nine concrete polygons, three of them not convex |
| `DiscreteGeometryConvexity/ParityData.lean`, `Parity/` | the 1656 compared rows |
| `AxiomAudit.lean`, `axiom_audit.txt` | axioms used by each of the 195 public theorems |
| `NegativeControls.lean` | twelve false claims that Lean refuses, each with a proof that it is false |
| `src/verify_package.py`, `verifier_receipt.txt` | the Python verifier and its output |
| `certificates.json`, `mutants.json`, `lean_verdicts.txt` | certificates, changed certificates, verdicts printed by Lean |
