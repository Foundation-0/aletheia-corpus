# Receipt: complex Householder-WY reflectors, impulse-train selectivity, product-sphere crest bounds

Package: `scratch/sprint_dec24/opus56_householder_wy_escapement_lean/`, laid out for `Foundation-0/math0/studies/householder-wy-resonant-escapement/`. Nothing was committed or pushed. `~/Projects/math0` (`bb2f250`) and `repos/math0` (`7abe6f2`) have clean working trees.

## Result

Every item in the brief is proved in Lean, except four statements that are false as written. Those are corrected, and the corrected versions are proved (Qualifications 1 to 4).

| Check | Result |
| :--- | :--- |
| `lake build` from an empty build directory, Lean `v4.36.0`, Mathlib `v4.36.0` (`fc4f59e5`) | rc 0, 0 warnings (warnings are errors) |
| `sorry`, `admit`, `native_decide`, `axiom` in the sources | none |
| Axioms over all 253 declarations (104 named theorems) | only `propext`, `Classical.choice`, `Quot.sound` |
| `leanchecker` kernel replay, 7 modules, one process each | rc 0 for all 7 |
| `leanchecker` on a true theorem outside the package (positive control) | rc 0 |
| `leanchecker` on a deliberately false theorem (negative control) | rejected: `declaration type mismatch` |
| Python oracle, `-I -B`, `-I -O -B`, `-I -B -W error` | rc 0, output identical to `certificate.json` |
| Oracle seeds 1, 2, 3 | 2871 checks pass for each |
| Bare `assert` / float literals / `__pycache__` | 0 / 0 / 0 |
| Divisions in the oracle that produced a float (temporary tracer, not shipped) | 0 of 18046 |
| Single-edit mutants of the oracle (temporary script, not shipped) | 24 of 24 detected |
| `sha256sum -c SHA256SUMS` | OK |

The negative control is the brief's inequality `3/64516 < 465/10^7`, added with the kernel check switched off. `#print axioms` shows nothing unusual for it; the replay rejects it.

## Qualifications

Corrections to the brief:

1. **`3/64516 < 4.65e-5` is false.** `3/64516` is larger by exactly `3/32258000000` (about 9.3e-11). Proved instead: `4.65e-5 < 3/64516 < 4.6501e-5`. The rounding error itself *is* below `4.65e-5` on every product of Bloch spheres at `L = 127`, by a parity argument: three odd squares never sum to `4L^2` (`bloch_grid_error_127`, `parity_gap`).
2. **`T + T* = T*(U*U)T` does not follow from unitary factors alone.** It fails for `u_1 = 0`, `beta_1 = 1` (`wy_orthogonality_fails_at_zero`). It is proved when all `u_j != 0`, or directly from the scalar conditions. The representation `Q = I - U T U*` needs no hypothesis.
3. **The real spectrum `{-1, +1}` needs dimension at least 2.** In dimension 1 it is `{-1}`.
4. **Strict monotonicity in `P` and the amplitude ratios need `alpha != 0`.** With `alpha = 0` every amplitude is 0.

Limits on interpretation:

5. **Resonance beats the half-period, not every period.** For `P* = 6`, `e^-gamma = 1/2`, period 1 gives a larger amplitude than period 6 (`resonance_not_global_max`). `P*` is the unique maximum over all periods if `P*` is 2, 3 or 4, or if `1 - e^(-gamma P*) < sin(2 pi/P*)` (`resonant_global_max`).
6. **The golden-ratio threshold in the brief is not needed.** The inequality holds for every `gamma > 0` and `h >= 1`, as the brief suspected.
7. **"No real integrator has a resonance" holds for a positive multiplier.** At `omega = pi` the multiplier is real and negative, and period 2 is best. No real multiplier of either sign prefers a period of 3 or more (`real_multiplier_obstruction`).
8. **Operation counts are multiply-adds** of schoolbook matrix products, proved for programs that count their own steps. Nothing was timed.
9. **The product of unit spheres lies on the sphere of radius `sqrt m`**, not on the unit sphere. The `sqrt m` comparison is still valid because the crest factor is scale invariant (`crest_smul`).
10. **`coth` is stated as `cosh/sinh`**, since Mathlib has no `coth`.
11. **The oracle works with a rational `r` in place of `e^-gamma`** and tests identities and finite samples. Limits and statements for all real parameters are covered only by Lean.
12. **The mathematics is classical.** No literature search for earlier formalizations was done.

## Conventions

`Q_r = H(u_1, beta_1) H(u_2, beta_2) ... H(u_r, beta_r)`: first reflector leftmost, new reflectors multiply on the right, `T` upper triangular with new column `-beta_(k+1) T_k U_k* u_(k+1)`. The associative form of the ket-bra sum uses fewer multiply-adds iff `d (m + n) < 2 m n`; the costs are equal exactly when `d (m + n) = 2 m n`.

## Theorems and axioms

`#print axioms` output for the 58 headline theorems (`axiom_audit.log`):

| Theorem (`HouseholderEscapement.`) | Location | Axioms |
| :--- | :--- | :--- |
| `householder_mul` | `Reflector.lean:55` | `propext, Classical.choice, Quot.sound` |
| `householder_unitary_iff` | `Reflector.lean:66` | `propext, Classical.choice, Quot.sound` |
| `householder_unitary_iff_norm` | `Reflector.lean:91` | `propext, Classical.choice, Quot.sound` |
| `householder_unitary_iff_phase` | `Reflector.lean:219` | `propext, Classical.choice, Quot.sound` |
| `householder_zero_vector` | `Reflector.lean:81` | `propext, Classical.choice, Quot.sound` |
| `det_householder` | `Reflector.lean:106` | `propext, Classical.choice, Quot.sound` |
| `det_householder_phase` | `Reflector.lean:225` | `propext, Classical.choice, Quot.sound` |
| `householder_eigen_action` | `Reflector.lean:116` | `propext, Classical.choice, Quot.sound` |
| `spectrum_householder` | `Reflector.lean:130` | `propext, Classical.choice, Quot.sound` |
| `spectrum_householder_of_subsingleton` | `Reflector.lean:158` | `propext, Classical.choice, Quot.sound` |
| `householder_real_unitary_iff` | `Reflector.lean:182` | `propext, Classical.choice, Quot.sound` |
| `householder_real_obstruction` | `Reflector.lean:194` | `propext, Classical.choice, Quot.sound` |
| `householder_phase_action` | `Reflector.lean:231` | `propext, Classical.choice, Quot.sound` |
| `householder_phase_mul` | `Reflector.lean:241` | `propext, Classical.choice, Quot.sound` |
| `phaseHom_embedding` | `Reflector.lean:265` | `propext, Classical.choice, Quot.sound` |
| `wy_merge` | `CompactWY.lean:26` | `propext, Classical.choice, Quot.sound` |
| `wyT_succ` | `CompactWY.lean:108` | `propext, Classical.choice, Quot.sound` |
| `wyT_one` | `CompactWY.lean:124` | `propext, Classical.choice, Quot.sound` |
| `wyT_upper_triangular` | `CompactWY.lean:130` | `propext, Classical.choice, Quot.sound` |
| `householder_product_wy` | `CompactWY.lean:216` | `propext, Classical.choice, Quot.sound` |
| `wyProd_mem_unitaryGroup` | `CompactWY.lean:225` | `propext, Classical.choice, Quot.sound` |
| `wyT_add_conjTranspose` | `CompactWY.lean:233` | `propext, Classical.choice, Quot.sound` |
| `householder_wy_orthogonality` | `CompactWY.lean:278` | `propext, Classical.choice, Quot.sound` |
| `householder_wy_inverse_identity` | `CompactWY.lean:287` | `propext, Classical.choice, Quot.sound` |
| `wy_orthogonality_fails_at_zero` | `CompactWY.lean:307` | `propext, Classical.choice, Quot.sound` |
| `ket_bra_reassociation` | `KetBra.lean:19` | `propext, Classical.choice, Quot.sound` |
| `ket_bra_reassociation_matrix` | `KetBra.lean:25` | `propext, Classical.choice, Quot.sound` |
| `ket_bra_operation_counts` | `KetBra.lean:110` | `propext, Classical.choice, Quot.sound` |
| `ket_bra_crossover` | `KetBra.lean:131` | `propext, Classical.choice, Quot.sound` |
| `ket_bra_crossover_square` | `KetBra.lean:141` | `propext, Classical.choice, Quot.sound` |
| `ket_bra_crossover_in_n` | `KetBra.lean:148` | `propext, Classical.choice, Quot.sound` |
| `oscillator_closed_form` | `Oscillator.lean:45` | `propext, Classical.choice, Quot.sound` |
| `oscillator_bibo_bound` | `Oscillator.lean:64` | `propext, Classical.choice, Quot.sound` |
| `bibo_bound_sharp` | `Oscillator.lean:169` | `propext, Classical.choice, Quot.sound` |
| `oscillator_between` | `Oscillator.lean:83` | `propext, Classical.choice, Quot.sound` |
| `amplitude_le_after_impulse` | `Oscillator.lean:159` | `propext, Classical.choice, Quot.sound` |
| `periodic_impulse_amplitude` | `Oscillator.lean:135` | `propext, Classical.choice, Quot.sound` |
| `tendsto_steadyAmp` | `Oscillator.lean:153` | `propext, Classical.choice, Quot.sound` |
| `real_limit_monotone_obstruction` | `Selectivity.lean:45` | `propext, Classical.choice, Quot.sound` |
| `real_multiplier_obstruction` | `Selectivity.lean:66` | `propext, Classical.choice, Quot.sound` |
| `resonant_period_selectivity` | `Selectivity.lean:110` | `propext, Classical.choice, Quot.sound` |
| `selectivity_ratio_asymptotics` | `Selectivity.lean:160` | `propext, Classical.choice, Quot.sound` |
| `resonant_global_max` | `Selectivity.lean:214` | `propext, Classical.choice, Quot.sound` |
| `resonant_global_max_small` | `Selectivity.lean:250` | `propext, Classical.choice, Quot.sound` |
| `resonance_not_global_max` | `Selectivity.lean:263` | `propext, Classical.choice, Quot.sound` |
| `product_sphere_crest_bound` | `CrestFactor.lean:93` | `propext, Classical.choice, Quot.sound` |
| `exists_abs_eq_peak` | `CrestFactor.lean:32` | `propext, Classical.choice, Quot.sound` |
| `crest_le_sqrt_dim` | `CrestFactor.lean:108` | `propext, Classical.choice, Quot.sound` |
| `crest_ceiling_reduction` | `CrestFactor.lean:127` | `propext, Classical.choice, Quot.sound` |
| `crest_smul` | `CrestFactor.lean:157` | `propext, Classical.choice, Quot.sound` |
| `bloch_crest_bound` | `CrestFactor.lean:168` | `propext, Classical.choice, Quot.sound` |
| `gridRound_spec` | `GridRounding.lean:19` | `propext, Classical.choice, Quot.sound` |
| `sphere_uniform_grid_error` | `GridRounding.lean:62` | `propext, Classical.choice, Quot.sound` |
| `roundState_grid_error` | `GridRounding.lean:84` | `propext, Classical.choice, Quot.sound` |
| `parity_gap` | `GridRounding.lean:107` | `propext, Classical.choice, Quot.sound` |
| `roundState_grid_error_parity` | `GridRounding.lean:176` | `propext, Classical.choice, Quot.sound` |
| `grid_error_attained_dim_four` | `GridRounding.lean:184` | `propext, Classical.choice, Quot.sound` |
| `bloch_grid_error_127` | `GridRounding.lean:208` | `propext, Classical.choice, Quot.sound` |

## Oracle

Seeds 1, 2, 3; 2871 exact checks each, a few seconds in total. Exact arithmetic over `Q`, `Q(i)` and `Q(zeta_2h)` for `h = 1..8`.

| Section | Checks per seed |
| :--- | ---: |
| compact_wy | 129 |
| crest | 211 |
| grid | 1187 |
| ket_bra | 301 |
| negative_controls | 8 |
| oscillator | 312 |
| reflector | 402 |
| selectivity | 321 |

Largest squared rounding error found on the Bloch sphere at `L = 127`: about 4.6366e-5, against the proved bound 4.64697e-5 (rounded up).

## SHA-256

```text
c75666b5df7a332bb2c9d839e7872a51eb4f8d2ab905e41f8f9f0e28f811562d  .gitignore
8215fe2930236280a8ba576f100fcc4383d92f1cb4ab2282d4a8d837e3c575a3  HouseholderEscapement.lean
ec02810f54d62d92141ed85c94ddf225ccaa5f5436c4617dd75fd1e9f2fdf125  HouseholderEscapement/CompactWY.lean
9c7a0a268c0092410d0508fb9d508b4b6f0cb6294982866a7993f3c43ed8c250  HouseholderEscapement/CrestFactor.lean
95174a2377372df62c4b40f4fdbe790cc979692e9b9540cc8b96b16c7d063027  HouseholderEscapement/GridRounding.lean
e79ced3491061d179dcf1b0fcb4f6dc390275a8f2f1c54441d39b7ad4fd2f5b1  HouseholderEscapement/KetBra.lean
353401b8a8c29e7a9a2a1e2a0c7600045d62b747ec85d000fbfbeb02865affb5  HouseholderEscapement/Oscillator.lean
ebef361eeea65632cc96f4c9d1525be0c46b4d03cd1bc478f6851ff018c7ea3d  HouseholderEscapement/Reflector.lean
593022f6b69a49510d1e1ab7fc3f91ef0c0509e742a1c7801a9cf0d72ae673b1  HouseholderEscapement/Selectivity.lean
7c7448f29a41a23b0aea165575a583e1eac53f05cac4ccf0ab493575b6f5b729  PROOFS.md
24b0310c31a0afee4965161d0bbe1373cc6174528a922bcd4299e262893be344  README.md
1a5e5e68bc0a6c3e51bb7b16730217a114afc2354222b628aef38f29669b4810  VerifyAxioms.lean
5e006c85c3e14a631fe1efebb9f4f5af692729907f4fd881c8403719d4017f35  axiom_audit.log
bdcb3b8e74e0e15df40b3479af3db840b9776e3f7ff1a6b706b72df366167acd  certificate.json
b0dfa9e6a098277b93be7fddf55e6b61860e74216c2b88318dae70b2f652a43e  lake-manifest.json
82b6a41bf5e15d8ca359d8ceb30eb32fdbedcb4752e0b5793239455da17c199b  lakefile.toml
582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a  lean-toolchain
0a7a3230cc6f82695d872837a802f15fe202920781a94e50d0abdffeef523662  verify_oracle.py
bce6a97e57a613e154679dc834fc3fe0b350583c8317fdc2d11333d9a6b542c6  SHA256SUMS
```
