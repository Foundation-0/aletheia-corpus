# Receipt: D4 orbit quotient, isotypic blocks and Schur complements

Package: `scratch/sprint_dec24/opus56_d4_schureig_lean/`, laid out for `Foundation-0/math0/studies/d4-orbit-quotient-and-schur-bounds/`. Nothing was committed or pushed. `repos/math0` (`7abe6f2`) and `repos/quotient-lp-bounds` (`abceb7f`) were only read; both working trees are clean.

## Result

Every item in the brief is proved in Lean, with the qualifications listed under "Qualifications".

| Check | Result |
| :--- | :--- |
| `lake build` from an empty build directory, Lean `v4.36.0`, Mathlib `v4.36.0` (`fc4f59e5`) | rc 0, 0 warnings (warnings are errors) |
| `sorry`, `admit`, `native_decide`, `axiom` in the sources | none |
| Axioms over all 424 declarations (165 named theorems) | only `propext`, `Classical.choice`, `Quot.sound` |
| `leanchecker` kernel replay, 8 modules, one process each | rc 0 for all 8 |
| `leanchecker` on a deliberately false theorem (control) | rejected |
| Python oracle, `-I -B`, `-I -O -B`, `-I -B -W error` | rc 0, output identical to `certificate.json` |
| Oracle seeds 1, 2, 3 | 673 checks pass for each |
| Bare `assert` / float literals / `__pycache__` | 0 / 0 / 0 |
| Single-edit mutants of the oracle (temporary script, not shipped) | 16 of 16 detected |
| `sha256sum -c SHA256SUMS` | OK |

## Qualifications

1. **`64 → 10` is exact only on the invariant subspace.** The 10×10 matrix does not determine `M` (`board_compression_not_faithful`). A lossless description needs all five blocks, 528 numbers instead of 4096.
2. **`>20x` is a ratio of `N^3` operation counts**: 2048/83 ≈ 24.7 with the E block solved twice, 2048/51 ≈ 40.2 with it solved once. Nothing was timed, and the change of basis is not counted.
3. **"Any group" in the LP theorem means any finite group**, since the average divides by `|G|`.
4. **The determinant formula for general groups is over ℂ.** For D4 it is also proved over ℝ.
5. **Toolchain.** `math0/lean` pins `v4.33.1`, while every existing `math0` study pins `v4.36.0`. This package follows the studies. Unlike the studies, it depends on Mathlib.
6. **Characteristic polynomials** are compared modulo two primes in the oracle; the identity itself is proved in Lean (`board_decomposition`).
7. **`leanchecker` crashes (signal 11) when given several modules in one process.** Two plain Mathlib modules crash it the same way, so this is the tool and not the package. Run one module per process, as in the README.

## Theorems and axioms

`#print axioms` output for the 43 headline theorems (`axiom_audit.log`):

| Theorem (`D4OrbitSchur.`) | Location | Axioms |
| :--- | :--- | :--- |
| `grid_action_formulas` | `Grid.lean:41` | `propext, Classical.choice, Quot.sound` |
| `grid_action_faithful` | `Grid.lean:50` | `propext, Classical.choice, Quot.sound` |
| `fixed_point_counts` | `Grid.lean:69` | `propext, Classical.choice, Quot.sound` |
| `burnside_count` | `Grid.lean:157` | `propext, Classical.choice, Quot.sound` |
| `card_orbit_quotient` | `Grid.lean:134` | `propext, Classical.choice, Quot.sound` |
| `card_orbit` | `Grid.lean:144` | `propext, Classical.choice, Quot.sound` |
| `orbit_size_census` | `Grid.lean:150` | `propext, Classical.choice, Quot.sound` |
| `board_gram` | `Reynolds.lean:325` | `propext, Classical.choice, Quot.sound` |
| `orbitIso_transpose_mul_self` | `Reynolds.lean:276` | `propext, Classical.choice, Quot.sound` |
| `orbitIso_mul_transpose` | `Reynolds.lean:289` | `propext, Classical.choice, Quot.sound` |
| `mul_orbitIso_eq` | `Reynolds.lean:298` | `propext, Classical.choice, Quot.sound` |
| `compress_mul` | `Reynolds.lean:224` | `propext, Classical.choice, Quot.sound` |
| `board_compression` | `Reynolds.lean:336` | `propext, Classical.choice, Quot.sound` |
| `board_compression_ratio` | `Reynolds.lean:349` | `propext, Classical.choice, Quot.sound` |
| `board_compression_not_faithful` | `Board.lean:109` | `propext, Classical.choice, Quot.sound` |
| `char_row_orthogonality` | `Characters.lean:79` | `propext, Classical.choice, Quot.sound` |
| `char_column_orthogonality` | `Characters.lean:85` | `propext, Classical.choice, Quot.sound` |
| `irr_census` | `Characters.lean:93` | `propext, Classical.choice, Quot.sound` |
| `irr_irreducible` | `Characters.lean:145` | `propext, Classical.choice, Quot.sound` |
| `d4_proj_eq` | `Characters.lean:165` | `propext, Classical.choice, Quot.sound` |
| `board_mult` | `Board.lean:46` | `propext, Classical.choice, Quot.sound` |
| `board_projectors` | `Board.lean:54` | `propext, Classical.choice, Quot.sound` |
| `board_decomposition` | `Board.lean:76` | `propext, Classical.choice, Quot.sound` |
| `board_orthogonal_block_diagonalization` | `Board.lean:129` | `propext, Classical.choice, Quot.sound` |
| `board_cubic_cost_ratio` | `Board.lean:26` | `propext, Classical.choice, Quot.sound` |
| `exists_unitSystem` | `MatrixUnits.lean:528` | `propext, Classical.choice, Quot.sound` |
| `UnitSystem.exists_adapted` | `MatrixUnits.lean:327` | `propext, Classical.choice, Quot.sound` |
| `UnitSystem.Adapted.V_mul_mul_U` | `MatrixUnits.lean:390` | `propext, Classical.choice, Quot.sound` |
| `UnitSystem.Adapted.det_eq_prod` | `MatrixUnits.lean:485` | `propext, Classical.choice, Quot.sound` |
| `UnitSystem.Adapted.charpoly_eq_prod` | `MatrixUnits.lean:494` | `propext, Classical.choice, Quot.sound` |
| `schur_equivariant` | `SchurComplement.lean:31` | `propext, Classical.choice, Quot.sound` |
| `block_schur` | `SchurComplement.lean:42` | `propext, Classical.choice, Quot.sound` |
| `det_schur_isotypic` | `SchurComplement.lean:50` | `propext, Classical.choice, Quot.sound` |
| `woodbury_isotypic` | `SchurComplement.lean:65` | `propext, Classical.choice, Quot.sound` |
| `posDef_pivot_and_schur` | `SchurComplement.lean:102` | `propext, Classical.choice, Quot.sound` |
| `schur_factorization_finite_group` | `SchurComplement.lean:121` | `propext, Classical.choice, Quot.sound` |
| `schur_factorization_D4` | `SchurComplement.lean:151` | `propext, Classical.choice, Quot.sound` |
| `lp_reynolds_preserves` | `QuotientLP.lean:75` | `propext, Classical.choice, Quot.sound` |
| `lp_values_eq` | `QuotientLP.lean:85` | `propext, Classical.choice, Quot.sound` |
| `lp_optimum_on_invariants` | `QuotientLP.lean:96` | `propext, Classical.choice, Quot.sound` |
| `lp_orbit_reduction` | `OrbitLP.lean:34` | `propext, Classical.choice, Quot.sound` |
| `board_lp_reduction` | `OrbitLP.lean:70` | `propext, Classical.choice, Quot.sound` |
| `lipschitz_orbit_bridge` | `OrbitLP.lean:81` | `propext, Classical.choice, Quot.sound` |

## Oracle

Seed 20261224, 673 exact checks, about 5 seconds. Fixed cells in the order `r0..r3, sr0..sr3`: `[64, 0, 0, 0, 0, 8, 0, 8]`. Projector ranks: `[10, 6, 6, 10, 32]`. Multiplicities `A1, A2, B1, B2, E` for the diagonal/off-diagonal split: pivot `[4, 0, 0, 4, 4]`, Schur complement `[6, 6, 6, 6, 12]`. Matrix SHA-256: `617f477bfddacf10ab06662a422641368ce4ff6270e32b167b5a398b27744482`.

| Section | Checks |
| :--- | ---: |
| action | 70 |
| block_diagonalization | 16 |
| characters | 451 |
| compression | 7 |
| matrix | 3 |
| negative_controls | 5 |
| projectors | 38 |
| quotient_lp | 65 |
| schur_complement | 14 |
| woodbury | 4 |

| Linear program | Optimum (both sizes) | Variables | Rows | Computed 64-variable vertex already invariant |
| :--- | ---: | :--- | :--- | :--- |
| `random_symmetric` | 306 | 64 → 10 | 25 → 4 | yes |
| `orbit_budget` | 377/2 | 64 → 10 | 11 → 11 | no |

## SHA-256

```text
c75666b5df7a332bb2c9d839e7872a51eb4f8d2ab905e41f8f9f0e28f811562d  .gitignore
24afb674646eecf7b170f6c533952e4326167fa257f2fe9f7170c0896b1aa1b8  D4OrbitSchur.lean
4b00913d7d5c7ce9504a67cc447aa04400214420e9b59bee8ea310c2300e852e  D4OrbitSchur/Board.lean
5e2e2544a997753ca9b474ba14f4daa63b11763f23a6e7b0f9b17b8584d4ba09  D4OrbitSchur/Characters.lean
9ab387618a9e209488a9bb38f79c2938125a8fcd51767014755c9ee31462291a  D4OrbitSchur/Grid.lean
eb9cab66f74c660712ebc27262a53aec63beb7ac3f715f82b7bab0ed35fdbc42  D4OrbitSchur/MatrixUnits.lean
b6b83cc46e6700cf4de2a05ce33f582eda094c9597ee49d4c4cc5f521dcf7757  D4OrbitSchur/OrbitLP.lean
ebca64f561567ac80a850fa2c056b0fb55958b81a9487a6ae28838a80c65c88c  D4OrbitSchur/QuotientLP.lean
60532997cc303cfea745a7fede86bc1423f87aa490ab5d71045c477d030c20ed  D4OrbitSchur/Reynolds.lean
b38ccc4375bfee3cb9ed3e2255d0edc9fdb99de4b00c0db1caedcf6572e82971  D4OrbitSchur/SchurComplement.lean
3be13e06bc315b1cf128e3361e17dd7ed72b6be05ee10b32cbfc85f8b006e527  PROOFS.md
a521a7d058766b8df3c55a8a1c5561f7400484eb36ad143b942414dc711fe636  README.md
9c9ba2b7bb3ebde91664a72958db5d525bfeb14fbe0b204ba937305363d35f5e  VerifyAxioms.lean
34488c84ad39d87f5aef97706c6a76e7026ca391867ecc616df753be7322e973  axiom_audit.log
6bec0d1f81d7afdfac311480d6c2aca1a8f38b47cc2d009419c8a9ffc8d6569b  certificate.json
9ba6f35bc5f1ccaad28241553909d6bcff511e963299c4204d652c678c04f500  lake-manifest.json
cf75e9b77de8e111190540889f7baff3dc5b84fa4c97afc7ccd519bf2d41b6e0  lakefile.toml
582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a  lean-toolchain
2db49bbf627792ecc6f3866b79092465008834a610659c236074618f9c6742dc  verify_d4_schureig.py
b2f9726ca6c6e821c2da904c742947d0c53a0951c250c995ed7eac0430feecbd  SHA256SUMS
```
