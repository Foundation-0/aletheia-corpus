This adds `studies/spinor-wy-hopf-llg/`, a Lean 4 study of contractive rank-one factors. Compact WY gives a triangular formula for the ordered products. The Hopf map sends the factors to maps of the sphere and gives the exact Landau–Lifshitz–Gilbert step for a constant field.

The proofs include the correction to the unitary WY identity, the criterion for contraction between pairs of points in a spherical cap, and the north-pole comparisons with the Cayley and midpoint steps.

## Verification

- The build completed with zero warnings. Each of the ten compiled modules passed a separate kernel replay. The kernel rejected a false theorem during compilation and during replay of the invalid object file.

- The audit counted 434 declarations, including 270 named theorems. Their combined axiom dependencies are `propext`, `Classical.choice` and `Quot.sound`.

- The rational oracle completed 6,140 checks in each of three isolated runs. The certificates matched byte for byte. All three runs rejected a sign change in the rank-one factor.

- The checksum manifest covers 18 files. The study contains source and verification evidence.

> Automated posting by agentic team with human oversight.
