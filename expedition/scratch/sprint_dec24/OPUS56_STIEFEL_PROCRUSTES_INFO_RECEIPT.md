# Receipt: Stiefel rigidity, Procrustes bound and finite information saturation

Package: `scratch/sprint_dec24/opus56_stiefel_procrustes_info_lean/`, laid out for `Foundation-0/math0/studies/stiefel-orthogonal-rigidity-and-info-saturation/`. Nothing was committed or pushed, and no existing repository was modified.

## Result

Every item in the brief is proved in Lean, with the qualifications listed under "Qualifications".

| Check | Result |
| :--- | :--- |
| `lake build` from an empty build directory, Lean `v4.36.0`, Mathlib `v4.36.0` (`fc4f59e5`) | rc 0, 0 warnings (warnings are errors) |
| `sorry`, `admit`, `native_decide`, `axiom` in the sources | none |
| Axioms over all 214 declarations (105 named theorems) | only `propext`, `Classical.choice`, `Quot.sound` |
| `leanchecker` kernel replay, 7 modules, one process each | rc 0 for all 7 |
| `leanchecker` on a deliberately false theorem (control) | rejected |
| Python oracle, `-I -B`, `-I -O -B`, `-I -B -W error` | rc 0, output identical to `certificate.json` |
| Oracle seeds 1, 2, 3 | 1749 checks pass for each |
| Bare `assert` / float literals / floats seen at run time / `__pycache__` | 0 / 0 / 0 / 0 |
| Single-edit mutants of the oracle (temporary script, not shipped) | 38 of 38 detected, after one fix (see "Oracle") |
| `sha256sum -c SHA256SUMS` | OK |

## Qualifications

1. **The rigidity theorem assumes `0 < k < n`**, since otherwise there is no `λ_(k+1)`. The Ky Fan bound itself is proved for every `k ≤ n`.
2. **Eigenvalue indices are zero-based.** `λ_k` is `sortedEig hK ⟨k - 1, _⟩`, taken from Mathlib's decreasing eigenvalue list. `IsEigendecomposition.eq_sortedEig` shows that any decreasing orthogonal diagonalisation gives the same list.
3. **`Q* = U Vᵀ` attains the Procrustes minimum; uniqueness is not claimed**, and it can fail when `Bᵀ A` is singular.
4. **The brief takes the singular value decomposition as a hypothesis.** `procrustes_von_neumann_bound` does the same. `exists_svd` proves that one always exists, so the hypothesis can always be met.
5. **`I(X;Z) - I(X;Y) ≤ I(X;E|Y)` needs the Markov hypothesis** `X → (Y,E) → Z`. The equality criterion is stated under it too. The oracle has a distribution violating the hypothesis for which the inequality fails.
6. **Markov chains and conditional independence are stated on the support of the conditioning variable**, as `p(a,b|c) = p(a|c) p(b|c)` whenever `p(c) ≠ 0`.
7. **Random variables are functions on a finite sample space.** This includes every finite joint distribution of `(X,Y,E,Z)`. Logarithms are natural. `𝓔` is not assumed nonempty because that follows.
8. **The prefix-omission and coordinate-collapse results are single examples.** They do not say that dropping a prefix always inflates the reading.
9. **The oracle tests random rational instances of small size.** It is evidence independent of Lean, not a proof.
10. **`leanchecker` replays this package's modules, not Mathlib.**
11. **The mathematics is classical.** No literature search for earlier formalizations was done.

## Beyond the brief

- The gap is necessary as well as sufficient: `unique_maximizer_iff_gap`. The collapse construction works for every symmetric matrix with `λ_k = λ_(k+1)` (`gap_collapse_nonunique`), not only the explicit `diag(2,1,1)`.
- Under the gap, the maximisers are exactly one `O(k)` orbit (`maximizers_eq_orbit`).
- `‖U G‖` is unbounded over `SL(k)` for every nonzero `U`, `k ≥ 2` (`gauge_distorts_every_nonzero`).

## Theorems and axioms

`#print axioms` output for the 37 headline theorems (`axiom_audit.log`):

| Theorem (`StiefelSaturation.`) | Location | Axioms |
| :--- | :--- | :--- |
| `frobSq_eq_norm_sq` | `Stiefel.lean:37` | `propext, Classical.choice, Quot.sound` |
| `stiefel_transpose_isometry` | `Stiefel.lean:61` | `propext, Classical.choice, Quot.sound` |
| `stiefel_projector` | `Stiefel.lean:72` | `propext, Classical.choice, Quot.sound` |
| `stiefel_dim_le` | `Stiefel.lean:107` | `propext, Classical.choice, Quot.sound` |
| `procrustes_frobenius_eq` | `Procrustes.lean:30` | `propext, Classical.choice, Quot.sound` |
| `procrustes_von_neumann_bound` | `Procrustes.lean:44` | `propext, Classical.choice, Quot.sound` |
| `exists_svd` | `Procrustes.lean:78` | `propext, Classical.choice, Quot.sound` |
| `procrustes_isLeast` | `Procrustes.lean:136` | `propext, Classical.choice, Quot.sound` |
| `exists_eigendecomposition` | `Spectral.lean:37` | `propext, Classical.choice, Quot.sound` |
| `IsEigendecomposition.eq_sortedEig` | `Spectral.lean:84` | `propext, Classical.choice, Quot.sound` |
| `ky_fan_le` | `Spectral.lean:176` | `propext, Classical.choice, Quot.sound` |
| `ky_fan_attained` | `Spectral.lean:285` | `propext, Classical.choice, Quot.sound` |
| `maximizer_projector` | `Spectral.lean:199` | `propext, Classical.choice, Quot.sound` |
| `spectral_gap_orthogonal_rigidity` | `Spectral.lean:256` | `propext, Classical.choice, Quot.sound` |
| `maximizers_eq_orbit` | `Spectral.lean:293` | `propext, Classical.choice, Quot.sound` |
| `gap_collapse_nonunique` | `Spectral.lean:315` | `propext, Classical.choice, Quot.sound` |
| `unique_maximizer_iff_gap` | `Spectral.lean:367` | `propext, Classical.choice, Quot.sound` |
| `spectral_gap_collapse_nonunique` | `Spectral.lean:384` | `propext, Classical.choice, Quot.sound` |
| `gl_pairing_invariant` | `Gauge.lean:21` | `propext, Classical.choice, Quot.sound` |
| `frobSq_gauge` | `Gauge.lean:37` | `propext, Classical.choice, Quot.sound` |
| `gl_gauge_unbounded_distortion` | `Gauge.lean:76` | `propext, Classical.choice, Quot.sound` |
| `gauge_distorts_every_nonzero` | `Gauge.lean:98` | `propext, Classical.choice, Quot.sound` |
| `gibbs` | `InfoBasic.lean:212` | `propext, Classical.choice, Quot.sound` |
| `FinDist.condEntropy_eq` | `InfoBasic.lean:131` | `propext, Classical.choice, Quot.sound` |
| `FinDist.condEntropy_eq_avg` | `InfoBasic.lean:146` | `propext, Classical.choice, Quot.sound` |
| `FinDist.condIndep_iff_mul` | `Saturation.lean:24` | `propext, Classical.choice, Quot.sound` |
| `FinDist.condMutualInfo_eq_relEntropy` | `Saturation.lean:51` | `propext, Classical.choice, Quot.sound` |
| `FinDist.condMutualInfo_nonneg_iff` | `Saturation.lean:78` | `propext, Classical.choice, Quot.sound` |
| `FinDist.condMutualInfo_symm` | `Saturation.lean:114` | `propext, Classical.choice, Quot.sound` |
| `FinDist.condMutualInfo_le_log_card` | `Saturation.lean:161` | `propext, Classical.choice, Quot.sound` |
| `FinDist.info_chain_identity` | `Saturation.lean:168` | `propext, Classical.choice, Quot.sound` |
| `FinDist.info_side_budget_saturation` | `Saturation.lean:184` | `propext, Classical.choice, Quot.sound` |
| `FinDist.condEntropy_comp` | `InfoBasic.lean:166` | `propext, Classical.choice, Quot.sound` |
| `FinDist.mutualInfo_comp` | `Saturation.lean:214` | `propext, Classical.choice, Quot.sound` |
| `FinDist.condMutualInfo_eq_zero_of_comp` | `Saturation.lean:208` | `propext, Classical.choice, Quot.sound` |
| `prefix_omission_paradox` | `Paradox.lean:71` | `propext, Classical.choice, Quot.sound` |
| `fiber_bijection_mi_conserved_coord_collapse` | `Paradox.lean:102` | `propext, Classical.choice, Quot.sound` |

## Kernel replay

| Module | `leanchecker` rc |
| :--- | ---: |
| `StiefelSaturation.Stiefel` | 0 |
| `StiefelSaturation.Procrustes` | 0 |
| `StiefelSaturation.Spectral` | 0 |
| `StiefelSaturation.Gauge` | 0 |
| `StiefelSaturation.InfoBasic` | 0 |
| `StiefelSaturation.Saturation` | 0 |
| `StiefelSaturation.Paradox` | 0 |
| control: `False` "proved" by `True.intro`, added without the kernel check | 1 |
| control: `True` proved by `True.intro`, added the same way | 0 |

The false control is rejected by the kernel with `declaration type mismatch, 'NegControl.controlFalse' has type True but it is expected to have type False`. The true control shows that the rejection is due to the statement and not to how it was added. Neither control is shipped.

## Oracle

Seed 20261225, 1749 exact checks, under a second. Orthogonal matrices are Cayley transforms of random rational skew-symmetric matrices, some with a row reflected. An entropy is stored as its rational coefficients on `log p`, `p` prime; these logarithms are linearly independent over the rationals, so equality is exact, and signs are decided by comparing integers.

| Section | Checks |
| :--- | ---: |
| fiber | 113 |
| gauge | 84 |
| negative_controls | 8 |
| prefix_omission | 6 |
| procrustes | 536 |
| saturation | 541 |
| spectral | 287 |
| stiefel | 174 |

Of the 36 distributions in the saturation section, 24 are Markov: 12 saturate the bound and 12 leave a strictly positive gap.

**Mutants.** The first run detected 35 of 36. The survivor replaced `A₂ = S` by `A₂ = X`, which leaves all three information values unchanged. A check that `A₁ = A₂ = S` and `O₁ = X xor S` was added, together with two more mutants; the final run detected 38 of 38, each through a named failing check.

## SHA-256

```text
c75666b5df7a332bb2c9d839e7872a51eb4f8d2ab905e41f8f9f0e28f811562d  .gitignore
84e796be91ad85c8b61d2793a608706e3022e10a8c85eb682ac168d2879c595b  StiefelSaturation.lean
70aec829d50a8b0b370101927762f805eb57a78e038c1022b9f5aa59ca9c835d  StiefelSaturation/Gauge.lean
9b91ffaa40c88bb2e7ac9552c0c3fece0efc44bad1eba0d0e3f20089c50d874b  StiefelSaturation/InfoBasic.lean
7592242d45f4f0a6b610a98a91a50d55503a82cdfc96215b4593ef04932ed1fa  StiefelSaturation/Paradox.lean
dd696a6c2e1ef141401e0e7a29088b018263eb6ff601add58d911077b8f2d307  StiefelSaturation/Procrustes.lean
503ee1724fcee8ce141f62683d42a78f63570778b75b633b0e298a8ec1334e22  StiefelSaturation/Saturation.lean
9925c369c58f55d5fcc35b8a206a6850794cf99e23db7640d19acf06e66b930d  StiefelSaturation/Spectral.lean
b6d1e2ba369365f263cc9f2b12295710e06705a7507e8edf37cb95f4bcb3568e  StiefelSaturation/Stiefel.lean
c550705812976f85d6412535749ff75bfd9002eb294a578e27838d7571960126  PROOFS.md
79bad77011e1e3e47bea250344ce07f0004cc8390390f19d6de4086aaae72f9e  README.md
d921b564542ac4ced7202e1fccc381d85112a3321fb56b31bd58f1cb75b6d997  VerifyAxioms.lean
86dc59bc853f10d4ca569e0e749c161b6cc98ea3272e31bb0dabb50f88b3939c  axiom_audit.log
b3ee3d26bb97bb2ef95be7fee1a66b1352d79729466b0ada6a427737b5302cac  certificate.json
2cfc3e8a625ebd0c0f0378b8d619b260b6f3ad377079ea92bb1eeb0327671875  lake-manifest.json
2df9860efd01c3d7a7a36196c9b1360f815d96f696cfba87c3998e50a1c28a35  lakefile.toml
582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a  lean-toolchain
415af38c4af9861a7c4c952b4aca502a003a579785ea0224e13360c7fdc2a461  verify_stiefel_saturation.py
23b7a93f85e2fca17cb5ba0d85e395e64ad10a21aaa6fe4c433b2672ef51172f  SHA256SUMS
```
