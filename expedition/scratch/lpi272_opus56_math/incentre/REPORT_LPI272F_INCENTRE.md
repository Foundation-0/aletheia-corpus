# LPI-272F: quadrilateral and simplex subdivision invariants

Status: Lean 4.37.1 single file, RC=0, no imports, no `sorry`; 31 `#guard_msgs in #print axioms` audits, all "does not depend on any axioms". Python: 3455 exact checks pass; stdout identical in all 3 modes, stderr empty.
Notation: `n = d+1`, `W = sum w_i`, `S(XYZ)` = signed area. Tags: [LEAN] kernel-proved; [PY] exact finite check; [PAPER] argument below, not formalized. Novelty (Law-4): [KNOWN] classical; [UNSEARCHED] derived here, no literature search was allowed, so no novelty is claimed.

## Lean theorems (all axiom-free)
1. `quad_defect` [LEAN][UNSEARCHED]: for ANY five points, `S(ABP)S(CDP) - S(BCP)S(DAP) = S(ACP)S(BDP)`.
2. `quad_cross_ratio` [LEAN][KNOWN]: the products agree if `P` is on AC **or** BD (one diagonal suffices). By 1 this is also necessary. `quad_cross_ratio_any_four_points`, `inter_on_diagonals`: explicit intersection, denominators cleared. If AC is parallel to BD the statement is the trivial `0 = 0`.
3. `area2_affine`, `triangle_partition`, `triangle_ray_slide`, `tetra_partition` [LEAN][KNOWN]: any `P`, signed.
4. `simplex_cevian`, `simplex_partition`, `simplex_ray_slide` [LEAN][KNOWN]: for all `d`, cell `i` has volume `w_i Vol`. Sliding by `t` toward `V_v` conserves the total, scales every cell `i != v` by `1-t`, and sends `w_v` to `(1-t)w_v + t`.
5. `inertia_conservation`, `fractal_inertia` [LEAN][KNOWN in substance]: volume-weighted solid second moments of the cells sum to the parent's, for all `d`, `k`, weights.
6. `fractal_cell_count`, `fractal_cell_volume`, `fractal_weight_moment`, `fractal_volume_moment`, `barycentric_uniform` [LEAN][KNOWN]: `n^k` cells, volume ratio `prod w / W^k`, `sum Vol^p = (sum w_i^p)^k Vol^p` (at `W=1`), ratio `1/(d+1)^k` at the centroid.
7. `scatter_contraction`, `fractal_scatter_contraction` [LEAN][UNSEARCHED]: mean vertex scatter contracts by exactly `(d^2+d-1)/(d+1)^2` per centroid level (5/9, 11/16, 19/25, 29/36, 41/49 for d=2..6).
8. `det_simplex_partition`, `det_barycentric_uniform`, `det3_eq_area2` [LEAN][KNOWN]: the Laplace determinant is proved alternating and multilinear for every `n`, so 4 and 6 are not vacuous.
9. `orthoscheme_count` (`d!`), `cube_cells_closed`, `cube_cells_recurrence` (`d!(d+1)^k`), `path_volume` [LEAN][KNOWN]; `orthoscheme_unit_volume`: every `|det| = 1`, [LEAN] for d<=4, [PY] for d<=6.

## Python only
- 7 named and 200 random convex quads; 400 random five-point defect checks; slides at t = 1/7, 1/2, 5/6; d = 2..6.
- Geometric cells to k = 5,5,4,3,2 for d = 2..6; k up to 5 in every d uses address products, not coordinates.
- Vertex matrices have spectrum `{1^d, w_i}`; their mean has `{1, (d/(d+1))^d}` (exponent = multiplicity) [PY].

## Euclidean incentre versus centroid
- Child areas are in ratio `a:b:c` [PY on 4 triangles][KNOWN]: uniform only for equilateral triangles.
- [PAPER][UNSEARCHED] Any interior `P` splits the smallest angle `m`, so some child angle is `<= m/2`. The incentre children have angles `A/2, B/2, 90+C/2`, so it attains `m/2`; after `k` levels its minimum is exactly `m/2^k`, the best possible for one-point subdivision.
- [PAPER] The centroid cell on the longest side `c` has height `h/3^k`, so `cot(min) >= 3^k c^2/(4 S)`: it degenerates at least like `3^-k`. [PY] k<=5 on 4 triangles.
- Sliding does not improve the minimum angle beyond `m/2` per level.

## Limits
Lean works over `Int` with cleared denominators; the angle results and general-d unit orthoscheme volume are not in Lean.

## SHA-256
- `IncentreQuadSimplex.lean`: `5e4e791fd59fe255bdc25cf5854d377933adacb3d09134f86aae54b9cbb6d7cc`
- `verify_incentre_subdivision.py`: `0d62aaca4bbf35c108fef9f2a349b0247bdc845a17f48a63063fc087d192b3b5`
- stdout (`-I -B`, `-I -O -B`, `-I -B -W error`): `9b73557a57870de6880c6a7105e7454c04e6d075f0e5c7482213ad8a08260e9d`
