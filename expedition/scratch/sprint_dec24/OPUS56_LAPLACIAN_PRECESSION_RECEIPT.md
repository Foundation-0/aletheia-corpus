# Receipt: nine-point Laplacian, spherical precession and carrier demodulation

Package: `scratch/sprint_dec24/opus56_laplacian_precession_lean/`, laid out for `Foundation-0/math0/studies/d4-isotropic-laplacian-and-spherical-precession/`. Nothing was committed or pushed, and no git repository was modified.

## Result

Every item in the brief is proved in Lean, with the corrections and qualifications below. Qualifications 1 to 3 limit how claims in the brief may be used.

| Check | Result |
| :--- | :--- |
| `lake build` from an empty build directory, Lean `v4.36.0`, Mathlib `v4.36.0` (`fc4f59e5`) | rc 0, 0 warnings (warnings are errors) |
| `sorry`, `admit`, `native_decide`, `axiom` in the sources | none |
| Axioms over all 327 declarations (146 named theorems) | only `propext`, `Classical.choice`, `Quot.sound` |
| `leanchecker` kernel replay, 8 modules, one process each | rc 0 for all 8 |
| `leanchecker` on a deliberately false theorem (control) | rejected, rc 1 |
| Python oracle, `-I -B`, `-I -O -B`, `-I -B -W error` | rc 0, output identical to `certificate.json` |
| Oracle seeds 1, 2, 3, in all three modes | 2475, 2477, 2477 checks pass |
| Bare `assert` / float literals / `__pycache__` | 0 / 0 / 0 |
| Single-edit mutants of the oracle (temporary script, not shipped) | 55 of 55 detected |
| `sha256sum -c SHA256SUMS` | OK |

## Qualifications

1. **Trapping at $\gamma=0$ holds only for a fixed field**, or one that stays in the plane (`meridian_trap_of_field_in_plane`). With a time-dependent field, $\gamma=0$ traps nothing: every differentiable curve on the unit sphere solves the $\gamma=0$ equation for $H(t)=s'(t)$ (`zero_precession_moving_field`). The theorem therefore does not show that a coupled spin system, whose fields change with its neighbours, needs $\gamma\ne0$.
2. **The brief's "midpoint" iteration needs a condition if it is implicit.** Induction works for explicit schemes with any coefficients. For the implicit midpoint rule it requires $1+\frac{h\alpha}2\,m\cdot H\ne0$ (`zero_precession_implicit_midpoint`). Without it the claim is false: with $\alpha=1$, $h=4$, $H=e_3$, one step can go from $-e_3$ to $e_1$ (`implicit_midpoint_can_escape`).
3. **In a fixed field, precession does not change the alignment.** Not only the instantaneous rate but the whole history of $s\cdot H$ is independent of $\gamma$ (`alignment_independent_of_precession`). What $\gamma$ adds is azimuth, at the rate $\gamma|H|$ (`llg_azimuth_law`).
4. **Isotropy at degree four is not fourth-order accuracy.** The nine-point symbol is $-|\xi|^2+\frac1{12}|\xi|^4+O(|\xi|^6)$ (`ninePoint_expansion`), so its leading error has the same order as for the five-point stencil. Only the direction dependence is gone. No nonzero stencil $(w_o,w_d)$ is isotropic through degree six (`no_sixth_order_isotropy`).
5. **The "if and only if" for $w_o=4w_d$ includes the zero stencil.** Uniqueness of the weights uses the normalisation $w_o+2w_d=1$. The one-parameter family likewise needs $w_o+2w_d\ne0$ (`zero_sum_normal_form`).
6. **The condition $w_o,w_d\ge0$ is sufficient, not necessary.** The exact condition is $w_o\ge0$ and $w_o+2w_d\ge0$ (`symbol_nonpos_iff`). The lattice energy theorems are proved for $w_o,w_d\ge0$ only.
7. **Dissipation is a statement about the operator and continuous time.** Explicit Euler steps of the nine-point stencil are stable only for $0\le\tau\le\frac38$ (`ninePoint_euler_iff`).
8. **Area is preserved only without damping.** Otherwise it changes at the rate $-2\alpha(s\cdot H)$ (`area_rate`).
9. **The demodulation identities say nothing about slowness of the envelope.** The second difference also contains the drift $-i\sin\omega\,(\Psi_{t+1}-\Psi_{t-1})$, so it is not a pure curvature term plus a shift unless $\sin\omega=0$.
10. **Existence of trajectories** is proved for every start when $\alpha=0$, and on the unit sphere off the axis for general $\alpha$. The other theorems apply to any solution.
11. **`leanchecker` replays the declarations of each module** and trusts the compiled Mathlib files it imports.
12. **The oracle is a test, not a proof.** The remainder bounds are tested at 21 rational points with a rational tolerance of $10^{-12}$; everything else is an exact identity. The number of checks varies slightly with the seed, because the normal form is skipped when $w_o+2w_d=0$.
13. **The mathematics is classical**, and no literature search was done.

## Beyond the brief

- The nine-point Laplacian is unique among all nine-parameter $3\times3$ tables; $D_4$ symmetry follows from isotropy through degree four and need not be assumed (`isotropic_through_four_iff`, `nine_point_unique`).
- The equivalence also holds for the symbol itself, with explicit remainder bounds on all of $\mathbb R^2$, and the single $45^\circ$ turn already detects anisotropy (`nine_point_unique_fourth_order_isotropy`).
- The full solution in a fixed field on the unit sphere, with uniqueness (`polar_hasDerivAt`, `llg_trajectory_unique`, `llg_azimuth_law`).
- The gauge law for differences of every order (`carrier_demod_diff_iterate`), and the link between Parts 2 and 3: demodulating the transverse component of $s$ at $\gamma|H|$ leaves an envelope of constant phase (`precession_envelope`).

## Theorems and axioms

`#print axioms` output for the 63 headline theorems (`axiom_audit.log`):

| Theorem (`LaplacianPrecession.`) | Location | Axioms |
| :--- | :--- | :--- |
| `d4_stencil_classification` | `Stencil.lean:181` | `propext, Classical.choice, Quot.sound` |
| `finrank_d4Invariants` | `Stencil.lean:230` | `propext, Classical.choice, Quot.sound` |
| `stencilOp_equivariant_iff` | `Stencil.lean:235` | `propext, Classical.choice, Quot.sound` |
| `d4_zero_sum_stencil` | `Stencil.lean:261` | `propext, Classical.choice, Quot.sound` |
| `finrank_d4ZeroSum` | `Stencil.lean:321` | `propext, Classical.choice, Quot.sound` |
| `zero_sum_normal_form` | `Stencil.lean:326` | `propext, Classical.choice, Quot.sound` |
| `stencilOp_planeWave` | `Symbol.lean:46` | `propext, Classical.choice, Quot.sound` |
| `lap_planeWave` | `Symbol.lean:61` | `propext, Classical.choice, Quot.sound` |
| `symbol_taylor_four` | `Symbol.lean:180` | `propext, Classical.choice, Quot.sound` |
| `symbol_taylor_six` | `Symbol.lean:214` | `propext, Classical.choice, Quot.sound` |
| `homogeneousComponent_symbolPoly` | `Symbol.lean:320` | `propext, Classical.choice, Quot.sound` |
| `p2_normalized_iff` | `Isotropy.lean:34` | `propext, Classical.choice, Quot.sound` |
| `nine_point_unique_fourth_order_isotropy` | `Isotropy.lean:102` | `propext, Classical.choice, Quot.sound` |
| `nine_point_weights` | `Isotropy.lean:158` | `propext, Classical.choice, Quot.sound` |
| `ninePoint_eq` | `Isotropy.lean:174` | `propext, Classical.choice, Quot.sound` |
| `ninePoint_expansion` | `Isotropy.lean:181` | `propext, Classical.choice, Quot.sound` |
| `five_point_not_isotropic` | `Isotropy.lean:197` | `propext, Classical.choice, Quot.sound` |
| `no_sixth_order_isotropy` | `Isotropy.lean:214` | `propext, Classical.choice, Quot.sound` |
| `fullSymbol_hasSum` | `Isotropy.lean:254` | `propext, Classical.choice, Quot.sound` |
| `isotropic_through_four_iff` | `Isotropy.lean:284` | `propext, Classical.choice, Quot.sound` |
| `nine_point_unique` | `Isotropy.lean:319` | `propext, Classical.choice, Quot.sound` |
| `symbol_nonpos_iff` | `Dissipation.lean:28` | `propext, Classical.choice, Quot.sound` |
| `nine_point_negative_semidefinite` | `Dissipation.lean:66` | `propext, Classical.choice, Quot.sound` |
| `checkerboard_undamped` | `Dissipation.lean:76` | `propext, Classical.choice, Quot.sound` |
| `ninePoint_symbol_range` | `Dissipation.lean:80` | `propext, Classical.choice, Quot.sound` |
| `ninePoint_euler_iff` | `Dissipation.lean:94` | `propext, Classical.choice, Quot.sound` |
| `energy_identity` | `Dissipation.lean:114` | `propext, Classical.choice, Quot.sound` |
| `energy_nonpos` | `Dissipation.lean:135` | `propext, Classical.choice, Quot.sound` |
| `energy_antitone` | `Dissipation.lean:194` | `propext, Classical.choice, Quot.sound` |
| `llg_field_orthogonal_to_s` | `Precession.lean:56` | `propext, Classical.choice, Quot.sound` |
| `llg_energy_derivative` | `Precession.lean:60` | `propext, Classical.choice, Quot.sound` |
| `zero_precession_field` | `Precession.lean:81` | `propext, Classical.choice, Quot.sound` |
| `zero_precession_field_mem` | `Precession.lean:86` | `propext, Classical.choice, Quot.sound` |
| `precession_breaks_meridian_trap` | `Precession.lean:106` | `propext, Classical.choice, Quot.sound` |
| `llgLin_hasDerivAt` | `Precession.lean:127` | `propext, Classical.choice, Quot.sound` |
| `area_rate` | `Precession.lean:144` | `propext, Classical.choice, Quot.sound` |
| `trajectory_normSq` | `Trajectory.lean:90` | `propext, Classical.choice, Quot.sound` |
| `trajectory_norm` | `Trajectory.lean:101` | `propext, Classical.choice, Quot.sound` |
| `trajectory_energy` | `Trajectory.lean:109` | `propext, Classical.choice, Quot.sound` |
| `alignment_independent_of_precession` | `Trajectory.lean:123` | `propext, Classical.choice, Quot.sound` |
| `llg_trajectory_unique` | `Trajectory.lean:144` | `propext, Classical.choice, Quot.sound` |
| `meridian_trap_of_field_in_plane` | `Trajectory.lean:178` | `propext, Classical.choice, Quot.sound` |
| `zero_precession_meridian_trap` | `Trajectory.lean:207` | `propext, Classical.choice, Quot.sound` |
| `zero_precession_meridian_trap_discrete` | `Trajectory.lean:229` | `propext, Classical.choice, Quot.sound` |
| `zero_precession_explicit_midpoint_mem` | `Trajectory.lean:242` | `propext, Classical.choice, Quot.sound` |
| `zero_precession_implicit_midpoint` | `Trajectory.lean:250` | `propext, Classical.choice, Quot.sound` |
| `implicit_midpoint_can_escape` | `Trajectory.lean:262` | `propext, Classical.choice, Quot.sound` |
| `zero_precession_moving_field` | `Trajectory.lean:276` | `propext, Classical.choice, Quot.sound` |
| `precession_preserves_symplectic_area` | `Trajectory.lean:292` | `propext, Classical.choice, Quot.sound` |
| `precession_closed_form` | `Trajectory.lean:355` | `propext, Classical.choice, Quot.sound` |
| `exists_frame` | `Trajectory.lean:440` | `propext, Classical.choice, Quot.sound` |
| `precession_azimuth` | `Trajectory.lean:455` | `propext, Classical.choice, Quot.sound` |
| `polar_hasDerivAt` | `Trajectory.lean:502` | `propext, Classical.choice, Quot.sound` |
| `llg_azimuth_law` | `Trajectory.lean:578` | `propext, Classical.choice, Quot.sound` |
| `carrier_demod_bijection` | `Demodulation.lean:47` | `propext, Classical.choice, Quot.sound` |
| `carrier_demod_norm` | `Demodulation.lean:71` | `propext, Classical.choice, Quot.sound` |
| `demod_add_two_pi` | `Demodulation.lean:75` | `propext, Classical.choice, Quot.sound` |
| `carrier_demod_diff` | `Demodulation.lean:95` | `propext, Classical.choice, Quot.sound` |
| `carrier_demod_diff_iterate` | `Demodulation.lean:108` | `propext, Classical.choice, Quot.sound` |
| `carrier_demod_second_diff` | `Demodulation.lean:136` | `propext, Classical.choice, Quot.sound` |
| `pure_carrier` | `Demodulation.lean:165` | `propext, Classical.choice, Quot.sound` |
| `envelope_recurrence` | `Demodulation.lean:191` | `propext, Classical.choice, Quot.sound` |
| `precession_envelope` | `PrecessionCarrier.lean:24` | `propext, Classical.choice, Quot.sound` |

## Kernel replay

| Module | `leanchecker` rc |
| :--- | ---: |
| `LaplacianPrecession.Stencil` | 0 |
| `LaplacianPrecession.Symbol` | 0 |
| `LaplacianPrecession.Isotropy` | 0 |
| `LaplacianPrecession.Dissipation` | 0 |
| `LaplacianPrecession.Precession` | 0 |
| `LaplacianPrecession.Trajectory` | 0 |
| `LaplacianPrecession.Demodulation` | 0 |
| `LaplacianPrecession.PrecessionCarrier` | 0 |
| control: "every stencil satisfies $w_o=4w_d$", added without kernel checking | 1 |
| control: a true statement added the same way | 0 |

The false control fails with `(kernel) declaration type mismatch`. The true control shows that the rejection is due to the statement and not to the way it was added. Both files were temporary and are not shipped.

## Oracle

Seed 20261225, 2477 exact checks, under a second. A further 200 seeds (1 to 200) were run in the default mode and all passed. Data SHA-256: `50a861b834625fb1777a34fdae0a31036e0e75e9e8d0d1525e010214f82597d3`.

| Section | Checks |
| :--- | ---: |
| demodulation | 176 |
| dissipation | 138 |
| exact_flows | 108 |
| isotropy | 1319 |
| llg_identities | 270 |
| meridian_trap | 88 |
| negative_controls | 7 |
| remainders | 210 |
| stencils | 137 |
| symbol | 24 |

Independent computations: the nine free weights with isotropy through degree four form a space of dimension 2, and through degree six of dimension 1 (multiples of the identity). The rotation used is $(3+4i)/5$, which has infinite order. On $(\mathbb Z/4)^2$ the kernel has dimension 1 for the nine-point stencil and 2 for the corner-only stencil.

The mutants cover all three parts, for example: the ratio 4 replaced by 2, wrong degree-four and degree-six coefficients, remainder constants too small, a sign condition that is too strict, reversed precession or damping, a missing term in the area derivative, the regularity factor of the midpoint rule, the sense and rate of rotation, and the signs in the gauge and dispersion terms. Each one was stopped by a failed check, not by a crash.

## SHA-256

```text
c75666b5df7a332bb2c9d839e7872a51eb4f8d2ab905e41f8f9f0e28f811562d  .gitignore
c038c43cd36fc33f2efebe27a3ca7c08ee6c08901277a5e852b6c2eb0a2f5008  LaplacianPrecession.lean
33303daf0ccebf058990c42e810df92a2f4191ecd40efd28c07338a452c2e6a8  LaplacianPrecession/Demodulation.lean
7665aa3009044dd2d7f6d9bcccdf588aff0f5cebf7e739ef6d09bce52ac45a4a  LaplacianPrecession/Dissipation.lean
c535952ce2b3d5c9c5798eb2ea37e7c409fa69ff2ba8cbfe5aebf0a9211bbb28  LaplacianPrecession/Isotropy.lean
049a4cccbed5b124ab4dc0c7818f2c59c308078d142125eb3729b97fece577a0  LaplacianPrecession/Precession.lean
83e227bf3588f999413ee1d00a66f5e404b5380c702eedcaab9bbc19a51ac32a  LaplacianPrecession/PrecessionCarrier.lean
7e0813e1f970ad84f354a961ba2b95dadb62194b31ca1c6b4dd27feb9d3913b3  LaplacianPrecession/Stencil.lean
5419872206820bc1757b24bea68e31eb8f72f94a1de42e436b11b36fd312d815  LaplacianPrecession/Symbol.lean
f217d2e38a0dd6a247ee098fb61230648ac50c5fce54741559f33f64e07d59d1  LaplacianPrecession/Trajectory.lean
ff6646696d8f4555715ac845703214813e9df8c0ad1e47a2f9a541be409732d0  PROOFS.md
d4207a2fae0b8adb3e8cd0b05b1134a8c7437a43b6a1d0ada1cd8a15f92eb89f  README.md
36ddf23229d4bc054fb1a8763876bd4b404a976d8b193cdfa9dab94ea36cf5d9  VerifyAxioms.lean
f9968de1a0bdc1c8e8f86cc07684e427aa3dc0f550736104b849d1b7b9279ae8  axiom_audit.log
b81b562de6987ff063bff910d479e42c617b0b84e3706558b0a5d4927e8aee62  certificate.json
8c83920809e16fb1c2036a03bbc88d6485dd9a6c3cdb25d766556ee30e13398b  lake-manifest.json
cd111cd519d304e36a10e1cf31c1bb34a82f0f4de14e58ea963bafb54988e50a  lakefile.toml
582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a  lean-toolchain
a54f9ac6d0fb55674b336adea9be3dee3829a09ae91e47fb25df22fd1650d28d  verify_laplacian_precession.py
044104e8d9e9b17984d94528a46a25b56c857296a8610b40137621f9d33fadf7  SHA256SUMS
```
