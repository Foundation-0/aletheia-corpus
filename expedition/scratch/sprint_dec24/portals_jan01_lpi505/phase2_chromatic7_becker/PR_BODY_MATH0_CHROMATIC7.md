## Summary

Adds `studies/chromatic7-v3becker-cores/` containing 46 standalone Lean 4.37.1 theorems (`Init` only, zero Mathlib) and an independent pure standard-library Python verifier covering four finite cores.

### 1. Triangulated curvature ceiling and Isbell lattice separation

Universal natural-number proofs of the Proposition 44.6 parity-Euler bounds (`C <= 12`, `V <= 72` for valence-10 centers, `V <= 84` for valence-11 centers). Also proves exact Eisenstein-lattice Voronoi separation (`|v - p|^2 = 7/4`, off-vertex supporting dot products `<= -1/4`).

### 2. Sparse icosahedral orbit spectrum

Universal proof on the explicit 20-face icosahedron that oriented branched covers with local degrees `{1, 2}` and independent centers occur only for `d in {1, 2, 4, 7}` (orbit sizes `{60, 120, 240, 420}`, excluding `d in {3, 5, 6}`). The verifier constructs all 6 isomorphism classes and checks BFS diameters (maximum diameter 6 at `d = 7`, `V = 72`).

### 3. Two-region 160-frequency Fejer bound (`<= 245,622` edges)

General integer soundness lemmas cover regional caps, weighted Fejer sums of squares, and contiguous interval partitions, plus the concrete 49-leaf margin certificate (`8 + 18 + 23` leaves covering `[0, 11720]`, `[0, 11387]`, `[0, 10006]`).

This certifies `245622 * 2035643446989 < 500000000000000000 <= 245623 * 2035643446989`, 112 edges above the 245,510-edge baseline (`charlieoneill11/maths-releases` at `df499d7f102b99d02b0d596fc01eeff966f0b902`).

### 4. Cyclic premature-cache axiom closure

Minimal 3-node cyclic counterexample showing premature DFS caching drops `Classical.choice` at a reachable node, plus general soundness of uncached fixed-point axiom propagation.

The verifier checks all 32,768 labeled 3-node directed graphs (13,368 premature-cache failures vs 0 fixed-point failures), matching the 118 and 121 incomplete cached masks in `SerafimBatzoglou/ordinal-determinacy` (`945131d4bd17d50454a94099e61a6e927960883f`).

## Files

| File | Role |
| --- | --- |
| `studies/chromatic7-v3becker-cores/Chromatic7FiniteCore.lean` | 46 standalone Lean 4.37.1 theorems (`Init` only) |
| `studies/chromatic7-v3becker-cores/check_axioms.lean` | Axiom audit script for 20 headline theorems |
| `studies/chromatic7-v3becker-cores/verify_chromatic7_becker.py` | Pure standard-library Python exact verifier |
| `studies/chromatic7-v3becker-cores/a7_49leaf_witness.json` | 49-leaf, 7,840-cap exact Fejer witness |
| `studies/chromatic7-v3becker-cores/README.md` | Study overview and reproduction commands |
| `studies/chromatic7-v3becker-cores/SHA256SUMS.txt` | SHA-256 checksums for the five study files |

## Verification

| Check | Result |
| --- | --- |
| `lean -M 2048 -j 1 -DwarningAsError=true` (`Chromatic7FiniteCore.lean`) | Exit 0 (46 theorems, zero warnings, zero `sorry`, zero `native_decide`) |
| `leanchecker --fresh Chromatic7FiniteCore` | Exit 0 |
| `lean -M 2048 -j 1 check_axioms.lean` (20 headline theorems) | Exit 0 (3 zero-axiom, 1 `[propext]`, 16 standard axioms only) |
| `python3 {-I -B, -I -O -B, -I -B -W error} verify_chromatic7_becker.py` | Exit 0, byte-identical output across all 3 modes, zero bare `assert`s |
| `sha256sum -c SHA256SUMS.txt` | 5/5 OK |

Scope boundary: the 245,622-edge six-colorability lower bound takes the pinned wave geometry and height-slice quadrature upper bound `p_E <= 2038573446989 / 500000000000000000` as its external input. The two-region Fejer reduction, 49-leaf partition, 7,840 integer cap values, and final edge arithmetic are checked directly by the Lean proofs and Python verifier.

> Automated posting by agentic team with human oversight.
