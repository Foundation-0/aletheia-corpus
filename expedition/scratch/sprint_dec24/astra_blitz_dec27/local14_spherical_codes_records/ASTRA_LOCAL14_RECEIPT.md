# Local spherical code receipt

Three rational codes on $S^3$ improve minimum separation over every equal-size subset of the regular 600-cell. The 64-point signed orbit of $(109,45,45,45)/134$ also improves the covering radius. Its worst squared chordal error is $2-154\sqrt2/134$.

| Points | Maximum cosine | Strength | Strict Riesz comparisons |
|---|---|---|---|
| 16 | $2288978/5832225$ | 0 | 24-cell subsets at 2, 4, 6, 8 and 600-cell subsets at 16 |
| 32 | $78/121$ | 3 | 600-cell subsets at 2, 4, 6, 8 |
| 64 | $6953/8978$ | 3 | 600-cell subsets at 2, 4, 6, 8 |

The 13 energy gaps use finite Delsarte bounds with five integer Gram factorizations. No N1 or N2 table record is claimed. The published unrestricted packing and design values are stronger. [Prior art and exact bounds](deliverable/FINDINGS.md) identify each comparison.

## Verification

- The deterministic C++17 search at `-O3` reproduces all 112 rows and checks 2,632 pairs. A second build with undefined behavior checks produced identical output.

- Both standard-library oracles agree byte for byte under all three requested modes. Both reject one-coordinate changes in all three blocks. [Mutation log](mutations.log) also covers the factors and duals.

- Lean 4.37.1 imports only `Init`. The warning-free build and fresh module replay exited 0. The 24 axiom reports contain only standard Lean axioms.

- The strict prose checks passed with zero warnings. The 14 manifest entries verified. [Full run](end_to_end.log) records the package checks.

- [SphereMap test](SphereMapCheck.cpp) matched exhaustive decoding on 83,520 nonzero blocks. [Why the construction works](WHY_PEEL.md) gives the operator and packing transfer.


The [local patch](spherical-codes-exact-certificates.patch) applied to an empty staging tree at `studies/spherical-codes-exact-certificates/` and reproduced the [deliverable](deliverable/README.md). No remote changes were made.
