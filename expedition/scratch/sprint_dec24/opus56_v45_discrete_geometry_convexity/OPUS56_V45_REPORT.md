# OPUS56_V45 report: convexity, Farkas and LP duality, Pick's theorem

**Status:** complete and sealed in `deliverable/`. Nothing committed, pushed or opened as a PR.

| Check (run on a clean copy of the sealed files) | Result |
| --- | --- |
| `lake build --wfail` (Lean 4.37.1, `Init` only, no packages) | exit 0, 0 warnings, 16 s |
| `leanchecker --fresh -v DiscreteGeometryConvexity` | exit 0, 70 s |
| Axiom audit (fails on any violation) | **195 public theorems, 4 axiom-free, 0 forbidden**; 1435 constants scanned |
| Axioms in use | only `propext`, `Classical.choice`, `Quot.sound` |
| Stored certificates | 228: 134 accepted, 94 tampered and refused with the expected code |
| Seeded mutants | 1428: 1338 refused, 90 still true; each of the 40 fault codes hit at least 8 times |
| Lean kernel against Python, fault code included | **1656 of 1656 agree** (`parity`) |
| Accepted claims recomputed by another method in Python | 224 of 224 |
| Three Python modes (`-I -B`, `-I -O -B`, `-I -B -W error`) | exit 0, empty stderr, identical to `verifier_receipt.txt` |
| Negative controls | 12 false claims refused by Lean, and 12 proofs that they are false |
| External tamper tests on temporary copies | 16 of 16 refused, 12 of them with checksums recomputed; untouched control copy passes |
| Weakened comparisons in the Python checker | 110 of 111 noticed by the rows; the last one cannot change any verdict |
| AST scan of `src/verify_package.py` | 0 asserts, 0 floats, 0 shadowed loop variables, stdlib only |
| Prose gate `--dupes --strict` | README and FINDINGS: 0 errors, 0 warnings |
| `SHA256SUMS` | 32 entries, verifies; no `.lake/`, `__pycache__`, `.pyc`, `.log` |

- SHA-256 of `SHA256SUMS`: `18b84cd8f340827e3f1d32824c91660870fc40b91f9c0a0d0f06034aad00f2ac`
- SHA-256 of `verifier_receipt.txt`: `8d73c3f8a861a7a559ba3abe534b2dc06a5582ad532afc00a92f54f03add8e10`

## Pillars

1. **Affine dependence, every `d`.** More than `d + 1` points are dependent, by Gaussian elimination. The simplex shows the bound is sharp.
2. **Radon, Carathéodory, Helly, every `d`.** All three with their sharpness statements. Helly is by induction through Radon, for arbitrary convex sets.
3. **Farkas, Gordan, separation, LP duality.** Exclusion and completeness for all rational matrices. Weak duality, complementary slackness as an equivalence, and strong duality both for two feasible problems and for a feasible bounded one.
4. **Lattice geometry.** Unimodular invariance, the elementary triangle equivalence, Pick's theorem for glued triangulations, Reeve's tetrahedra for all `r ≥ 1`, `no_pick_in_space`, and planar hull certificates.
5. **Checker.** 14 kinds, 40 typed faults, `check_sound` for every kind, `accepted_rows_valid` for every accepted row.

## Refinements

- `helly` assumes only that every `d + 1` different sets meet. This is weaker than the assumption in the brief, so the theorem is stronger.
- `radon_sharp` covers any two disjoint sets of corners. `caratheodory_sharp` also covers repeated corners.
- Farkas' lemma is proved by eliminating one column at a time (exact pivoting), not by Fourier-Motzkin elimination.
- For Pick, the package also proves that the closed triangles contain the listed lattice points and no others, that triangles do not overlap, that edges match, and that interior points are surrounded.
- The first set of rows missed some limit cases: 20 of 111 weakened comparisons went unnoticed. 18 hand-worked edge cases closed this gap.

## Honest limits

- **Pick's theorem is proved for the inductive class `Region`**: elementary triangles glued along common paths. That every simple lattice polygon, or every edge-to-edge triangulation of one, arises this way is known but not proved here.
- Interior and boundary points of a `Region` are defined by the gluing rules. That they match the topology of the plane figure is checked by Python on the accepted polygons only.
- Triangles in a `Region` have double area one. Triangulations with larger triangles must be refined first.
- Certificates hold integers with common denominators, sizes capped at 12 (polygons at 40 steps). The theorems have no such caps.
- Soundness of the checker is proved, completeness is not. Parity covers the 1656 listed rows only.
- Existence proofs are classical and yield no algorithm. The mathematics is classical and no literature search was made.
- `AxiomAudit.lean` imports `Lean` for the audit; the library itself imports nothing outside `Init`.
