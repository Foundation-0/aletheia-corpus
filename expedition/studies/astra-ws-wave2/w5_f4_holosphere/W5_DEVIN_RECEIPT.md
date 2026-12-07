# W5 clean-room verification receipt

## Which representation?

| Action / section | Group order | Generator degrees | Hilbert dimensions, degrees 1 through 8 |
|---|---:|---|---|
| Adjoint (52D), restricted to a Cartan (4D) | 1152 | 2, 6, 8, 12 | 0, 1, 0, 1, 0, 2, 0, 3 |
| Signed permutations on 4D | 384 | 2, 4, 6, 8 | 0, 1, 0, 2, 0, 3, 0, 5 |
| Trace-zero Albert (26D), restricted to its diagonal plane | 6 | 2, 3 | 0, 1, 1, 1, 1, 2, **1**, 2 |
| Same plane, also quotienting by sign | 12 | 2, 6 | 0, 1, 0, 1, 0, 2, 0, 2 |

Group orders in the table are for the **section actions**, not for the compact Lie group. For the adjoint action, Chevalley restriction identifies the invariant ring with the Weyl invariants on the Cartan. The `F4` exponents are 1, 5, 7, 11. The reflection-group polynomial-ring theorem therefore leaves only `1, p2, p2^2` below degree 6. On any sphere their intrinsic gradient and Hessian vanish, not just their variation on root directions. The sextic satisfies `12 J6 = 4 sum_short (r.x)^6 - 9 p2^3`; in particular `J6(2,2,0,0) = -128`, not -32. The `B4` quartic `sum x_i^4` already gives 16 versus 4 at squared radius 4.

For `F4 = Aut(J3(O))`, the Albert spectral theorem gives a diagonal representative unique up to permutation; the trace-zero condition leaves two eigenvalue coordinates. Symmetric polynomials restrict to `R[e2,e3] = R[tr(X^2), det X]`; both generators extend off the diagonal. Here `e2 = -tr(X^2)/2` and `e3 = det X = tr(X^3)/3` (Jordan powers). The cubic is independent, so the unconditional adjoint obstruction does **not** transfer. Antipodal symmetry instead gives `R[tr(X^2), (det X)^2]`, restoring radiality below degree 6. In degree 7 there is just one unrestricted monomial, `e2^2 e3`.

## Exact oracle

- Independent oriented Fano multiplication and rational elimination give commuting-endomorphism ranks 12/16 and 63/64 (nullities 4 and 1), with `Jacobi(e2,e1,e4) = -12 e7` for the left-nested commutator convention.
- All 30 deterministic dense rational Hermitian `J3` pairs have zero Jordanator. These checks are not a proof of the full Albert theorem. For the sparse `J4` pair the **ordinary** Jordanator has only `(2,4) = -e6/2` and `(4,2) = +e6/2` (one-based); with the ordinary matrix square and two doubled Jordan products the integer defect is four times this.
- Coefficientwise differentiation on spanning tangent vector fields gives Hessian rank 0 and all three zero modes for the low-degree Cartan basis. For `J6` on the unit sphere the three eigenvalues are all -2 at short roots and all +2 at long-root directions. The ray `(1,2,3,5)` has nonzero tangential gradient and Hessian rank 3; one such ray certifies generic nonvanishing, not nondegeneracy at every point.
- Six negative controls exercise the actual Jordan, associativity, quartic-invariance, intrinsic-Hessian, group-table and representation gates. Unexpected exceptions or successful acceptance fail the check.

## HoloSphere

Balanced held-out accuracy, eight seeds; columns are cumulative polynomial degrees. Each seed uses three training orbits and three distinct test orbits per class. Exact group averages of coordinate powers give features `phi_k`; their inner-product kernel is fit by pairwise rational ridge least squares. Each complete, uniformly weighted orbit contributes one projected row. Only the displayed standard deviations use floating point.

| Task | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---:|---:|---:|---:|---:|---:|
| Cartan `W(F4)` | 1/3 | 1/3 | 1/3 | 1/3 | 1/3 | 1 |
| `W(B4)` axes/corners | 1/2 | 1/2 | 1/2 | 1 | 1 | 1 |
| Albert signed spectra | 1/2 | 1/2 | 1 | 1 | 1 | 1 |
| Albert sign-even spectra | 1/2 | 1/2 | 1/2 | 1/2 | 1/2 | 1 |

Feature standard deviation is **exactly zero** in every chance cell. The unaveraged quartic changes on 362/576 sampled Weyl rotations and gets 42/72 Cartan test predictions right: above chance on these draws, but not an invariant separator. The Cartan base orbit sizes are 24, 24, **96**: the 32 three-axis vertices generate another 64 half-integral directions. Training includes unperturbed representatives; held-out perturbations are drawn before group action, not independently on each rotated point. The signed Albert task uses opposite spectra. Its sign-even counterpart compares **different antipodal classes** on the same trace sphere: antipodes themselves remain indistinguishable at every degree.


## Lean 4.36.0 Certificate

`F4OctonionCert.lean` (Pure-`Init` only; zero `Mathlib`, zero `import Lean`, zero `partial`, zero `elab`, zero `sorry`) compiled cleanly via `lake build` (`RC=0`, `0` warnings). The 1-to-1 axiom audit in `VerifyAxioms.lean` verified all **168/168 theorems** report literal `[]` (`does not depend on any axioms`, `missing=0`, `extra=0`). `lake env leanchecker --fresh` returned `RC=0` for `F4OctonionCert` and `RC=0` for `VerifyAxioms`, and `aletheia audit-check --lean-audit --allow-project-import F4OctonionCert --safety-scan --include-host-hygiene --strict-ancestors` returned `PASS` (`0` findings).
