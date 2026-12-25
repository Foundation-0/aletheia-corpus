# Receipt: weighted Cauchy–Binet, Faddeev–LeVerrier and orientation

Package: `scratch/sprint_dec24/opus56_cauchy_binet_faddeev_lean/`, laid out for `Foundation-0/math0/studies/cauchy-binet-faddeev-pushforward/`. Nothing was committed or pushed, and no git repository was modified.

## Result

Every item in the brief is proved in Lean, with the corrections and qualifications below. The first one changes a claim in the brief.

| Check | Result |
| :--- | :--- |
| `lake build` from an empty build directory, Lean `v4.36.0`, Mathlib `v4.36.0` (`fc4f59e5`) | rc 0, 0 warnings (warnings are errors) |
| `sorry`, `admit`, `native_decide`, `axiom` in the sources | none |
| Axioms over all 115 declarations (79 named theorems) | only `propext`, `Classical.choice`, `Quot.sound` |
| `leanchecker` kernel replay, 8 modules, one process each | rc 0 for all 8 |
| `leanchecker` on a deliberately false theorem (control) | rejected, rc 1 |
| Python oracle, `-I -B`, `-I -O -B`, `-I -B -W error` | rc 0, output identical to `certificate.json` |
| Oracle seeds 1, 2, 3, in all three modes | 836, 835, 837 checks pass |
| Bare `assert` / float literals / `__pycache__` | 0 / 0 / 0 |
| Single-edit mutants of the oracle (temporary script, not shipped) | 34 of 34 detected |
| `sha256sum -c SHA256SUMS` | OK |

## Qualifications

1. **The moment matrix in the brief is blind to reflections if both factors are equivariant.** For $M=\frac1N\hat U(X)^\top F(X)$ with both $\hat U$ and $F$ rotating with the points, $M(XQ^\top)=Q\,M(X)\,Q^\top$ and $\det M$ does not change sign (`moment_two_sided_blind`). The sign law requires exactly one equivariant factor and one invariant factor (`moment_rightCovariant`, `moment_leftCovariant`). Any use of $\det M$ as a chirality signal should check this first.
2. **$\det M(X)\ne0$ proves chirality; $\det M(X)=0$ proves nothing.** If a reflection fixes the labelled cloud, then $\det M(X)=0$ for every one-sided covariant $M$ (`det_eq_zero_of_achiral`). This includes every cloud in a hyperplane with $n^\top n\neq0$ (`det_eq_zero_of_hyperplane`). The converse fails, since $M=0$ is covariant.
3. **The update rule has no power of $\lambda$.** The brief says a new point shifts $e_p$ by $\lambda^{p-1}u^\top B_{p-1}u$. The coefficient itself shifts by $w\,u^\top B_{p-1}(S)\,u$ (`detCoeff_add_rank_one`); the power of $\lambda$ belongs to the generating function.
4. **Complexity statements are integer inequalities; nothing was timed.** $\binom Np>Nd^2$ is proved for $2\le p\le N-2$ and $N>2d^2+1$. The threshold is exact for $p=2$, so for smaller $N$ the direct pair sum has no more terms than forming $S$. The bound on $p$ cannot be dropped, since it fails at $p=N-1$ (`subset_count_not_dominant`). For $p>d$ the sum is zero anyway.
5. **The $O(d^2)$ update cost is an observation, not a theorem.** It is the cost per coefficient when all $d$ coefficients are updated from the vectors $S^kx$ (`quadratic_eq_krylov_sum`).
6. **Hypotheses on the ring.** $\det Q=\pm1$ needs an integral domain (counterexample over $\mathbb Z/8$: `det_orthogonal_needs_domain`), and separation needs $2\ne0$. The trace identity $m\,e_m=\mathrm{tr}(SB_{m-1})$ holds over every commutative ring, but the recursion that divides by $m$ is proved for $\mathbb Q$-algebras.
7. **The mathematics is classical.** Mathlib supplies the principal-minor expansion of $\det(1+\lambda M)$, the Weinstein–Aronszajn identity and Cayley–Hamilton. A text search of Mathlib `v4.36.0` found no Cauchy–Binet theorem, and its determinant lemma assumes a unit determinant. No wider literature search was done.
8. **The oracle is a test, not a proof.** It covers $d\le4$ and $N\le6$ on random rational data. The number of checks varies slightly with the seed, because singular $I+\lambda S$ and vanishing $\det M$ are skipped where the statement assumes otherwise.

## Beyond the brief

- $x^\top B_p(S)\,x$ is the weighted sum of the Gram determinants of $x$ together with each $p$-subset (`quadratic_eq_bordered_gram_sum`).
- The matrix determinant lemma holds for every square matrix over every commutative ring (`det_add_vecMulVec`).
- For $M=W^\top X$ the Gram matrix determines $(\det M)^2$ (`det_sq_function_of_gram`).

## Theorems and axioms

`#print axioms` output for the 47 headline theorems (`axiom_audit.log`):

| Theorem (`CauchyBinetFaddeev.`) | Location | Axioms |
| :--- | :--- | :--- |
| `cauchy_binet` | `CauchyBinet.lean:22` | `propext, Classical.choice, Quot.sound` |
| `weighted_cauchy_binet_charpoly` | `CauchyBinet.lean:45` | `propext, Classical.choice, Quot.sound` |
| `ordered_tuple_pushforward` | `CauchyBinet.lean:115` | `propext, Classical.choice, Quot.sound` |
| `coeff_eq_inv_factorial_smul_tuple_sum` | `CauchyBinet.lean:130` | `propext, Classical.choice, Quot.sound` |
| `pushforward_vanishes_above_dim` | `CauchyBinet.lean:147` | `propext, Classical.choice, Quot.sound` |
| `det_gram_eq_sum_sq` | `Positivity.lean:17` | `propext, Classical.choice, Quot.sound` |
| `weighted_gram_pushforward_nonneg` | `Positivity.lean:48` | `propext, Classical.choice, Quot.sound` |
| `mul_lt_choose_two_iff` | `Counting.lean:35` | `propext, Classical.choice, Quot.sound` |
| `subset_count_dominates` | `Counting.lean:53` | `propext, Classical.choice, Quot.sound` |
| `subset_count_dominates_total` | `Counting.lean:59` | `propext, Classical.choice, Quot.sound` |
| `subset_count_not_dominant` | `Counting.lean:69` | `propext, Classical.choice, Quot.sound` |
| `tuple_count_dominates_iff` | `Counting.lean:76` | `propext, Classical.choice, Quot.sound` |
| `det_one_add_X_smul_eq_sum` | `Basic.lean:68` | `propext, Classical.choice, Quot.sound` |
| `coeff_adjugate` | `Faddeev.lean:29` | `propext, Classical.choice, Quot.sound` |
| `faddeevB_eq_sum` | `Faddeev.lean:52` | `propext, Classical.choice, Quot.sound` |
| `cayley_hamilton_termination` | `Faddeev.lean:71` | `propext, Classical.choice, Quot.sound` |
| `mul_faddeevB_pred` | `Faddeev.lean:101` | `propext, Classical.choice, Quot.sound` |
| `adjugate_one_add_X_smul` | `Faddeev.lean:110` | `propext, Classical.choice, Quot.sound` |
| `one_add_X_smul_mul_sum` | `Faddeev.lean:122` | `propext, Classical.choice, Quot.sound` |
| `derivative_det` | `Faddeev.lean:137` | `propext, Classical.choice, Quot.sound` |
| `faddeev_leverrier_trace_recurrence` | `Faddeev.lean:160` | `propext, Classical.choice, Quot.sound` |
| `faddeevLeVerrier_eq` | `Faddeev.lean:190` | `propext, Classical.choice, Quot.sound` |
| `thomson_schur_quadratic_resolvent` | `Resolvent.lean:21` | `propext, Classical.choice, Quot.sound` |
| `det_add_vecMulVec` | `Resolvent.lean:58` | `propext, Classical.choice, Quot.sound` |
| `det_rank_one_bordering` | `Resolvent.lean:83` | `propext, Classical.choice, Quot.sound` |
| `det_rank_one_bordering_polynomial` | `Resolvent.lean:90` | `propext, Classical.choice, Quot.sound` |
| `detCoeff_add_rank_one` | `Resolvent.lean:107` | `propext, Classical.choice, Quot.sound` |
| `append_point_update` | `Resolvent.lean:133` | `propext, Classical.choice, Quot.sound` |
| `quadratic_eq_krylov_sum` | `Resolvent.lean:125` | `propext, Classical.choice, Quot.sound` |
| `quadratic_eq_bordered_gram_sum` | `Resolvent.lean:149` | `propext, Classical.choice, Quot.sound` |
| `det_orthogonal` | `Chirality.lean:29` | `propext, Classical.choice, Quot.sound` |
| `det_orthogonal_needs_domain` | `Chirality.lean:34` | `propext, Classical.choice, Quot.sound` |
| `det_chirality_transform` | `Chirality.lean:39` | `propext, Classical.choice, Quot.sound` |
| `moment_rightCovariant` | `Chirality.lean:71` | `propext, Classical.choice, Quot.sound` |
| `moment_leftCovariant` | `Chirality.lean:75` | `propext, Classical.choice, Quot.sound` |
| `moment_two_sided_blind` | `Chirality.lean:82` | `propext, Classical.choice, Quot.sound` |
| `det_special_orthogonal_invariant` | `Chirality.lean:103` | `propext, Classical.choice, Quot.sound` |
| `det_reflection_neg` | `Chirality.lean:109` | `propext, Classical.choice, Quot.sound` |
| `gram_blind_to_chirality` | `Chirality.lean:125` | `propext, Classical.choice, Quot.sound` |
| `scatter_blind_to_chirality` | `Chirality.lean:158` | `propext, Classical.choice, Quot.sound` |
| `exists_reflection` | `Chirality.lean:175` | `propext, Classical.choice, Quot.sound` |
| `det_separates_mirror_image` | `Chirality.lean:189` | `propext, Classical.choice, Quot.sound` |
| `det_not_function_of_gram` | `Chirality.lean:198` | `propext, Classical.choice, Quot.sound` |
| `det_eq_zero_of_achiral` | `Chirality.lean:207` | `propext, Classical.choice, Quot.sound` |
| `det_eq_zero_of_hyperplane` | `Chirality.lean:237` | `propext, Classical.choice, Quot.sound` |
| `det_sq_function_of_gram` | `Chirality.lean:216` | `propext, Classical.choice, Quot.sound` |
| `chirality_witness` | `Chirality.lean:229` | `propext, Classical.choice, Quot.sound` |

## Kernel replay

| Module | `leanchecker` rc |
| :--- | ---: |
| `CauchyBinetFaddeev.Basic` | 0 |
| `CauchyBinetFaddeev.CauchyBinet` | 0 |
| `CauchyBinetFaddeev.Positivity` | 0 |
| `CauchyBinetFaddeev.Counting` | 0 |
| `CauchyBinetFaddeev.Faddeev` | 0 |
| `CauchyBinetFaddeev.Resolvent` | 0 |
| `CauchyBinetFaddeev.Chirality` | 0 |
| `CauchyBinetFaddeev.FinForm` | 0 |
| control: `1 = 2` added without kernel checking | 1 |
| control: `2 = 2` added the same way | 0 |

The false control fails with `(kernel) declaration type mismatch`. The true control shows that the rejection is due to the statement and not to the way it was added. Both files were temporary and are not shipped.

## Oracle

Seed 20261225, 837 exact checks, under a second. A further 80 seeds (1 to 80) were run in the default mode and all passed. Data SHA-256: `43ac19946be1d25482fed3e62e60cca1b143b3ad712a8a8bbe2ef8badb3cd053`.

| Section | Checks |
| :--- | ---: |
| cauchy_binet | 5 |
| chirality | 108 |
| counts | 63 |
| faddeev | 121 |
| negative_controls | 7 |
| ordered_tuples | 58 |
| positivity | 247 |
| resolvent | 166 |
| vanishing | 22 |
| weighted_expansion | 40 |

First $N$ with $\binom N2>Nd^2$, for $d=1,\dots,6$: 4, 10, 20, 34, 52, 74.

The mutants cover all three parts, for example: permutation sign, dropped weight, missing $p!$, vanishing claimed at $p=d$, threshold off by one, recurrence and trace signs, cofactor transpose, missing factor $\mu$, sign law dropped or wrongly applied to the two-sided case.

## SHA-256

```text
c75666b5df7a332bb2c9d839e7872a51eb4f8d2ab905e41f8f9f0e28f811562d  .gitignore
5c235e48dd3b9a6546495770b6a9ed848edde368da70f8a1cf643b55e3c69a1f  CauchyBinetFaddeev.lean
bab68a4ae6cc7c0ebc224c112f1422a2ada0a3630091b98f121acd81ee450ae7  CauchyBinetFaddeev/Basic.lean
b8a08235c6ad6efc8439729b733fcb96514358c7ffc96b93ae87c765dec1e65c  CauchyBinetFaddeev/CauchyBinet.lean
4f43eec8a69fec35d267c4d69f6da91e01cb25cdf8692a03c7210b9dc4cf44ad  CauchyBinetFaddeev/Chirality.lean
17298a066f05656d6a39cb5b4adc15da883087f3496d696a13f87d0c5d9d9894  CauchyBinetFaddeev/Counting.lean
83555f7a6e2ab37012e6e052cbcad3079245b0b663cefe8eb3e32277b74f94d1  CauchyBinetFaddeev/Faddeev.lean
08b09cbb876f7798c340dcf009c2edd8a8702bdcde517c1dd55b29651857307a  CauchyBinetFaddeev/FinForm.lean
07974978c0ba90a9f864bb2816659ddf865261163554a8407f04ca3a56e47a99  CauchyBinetFaddeev/Positivity.lean
cf690816779350b59c7c67d4470d58e91a74089531121570ff135bbe1a6b0cdb  CauchyBinetFaddeev/Resolvent.lean
8ed1bd2425d8557b4b0b7ded1c3851385f0b7a57c6630d6f960bd201d88818fe  PROOFS.md
489ac802ef5497a3505f97007eddce1f9fdc07018930e621003818801b9e23c0  README.md
bda07d6cd4bd3b822bd9aa5a86163beeff9b0da6c979306c574ea304e819abd7  VerifyAxioms.lean
bc3e07cd3fc7d3f266ddceb8367ae18ca9268b9799981f77613491002dd768f8  axiom_audit.log
2428b7c341d982234a95ef129f3d2aeb6815dc3e88f79ed6b45c56b98c3ae9a5  certificate.json
d60c9a0ece3c60c4e903797688d22f46377cb25f96cfb7536871abb6480e19d9  lake-manifest.json
b2d4852dc3b3d1643ca32a6e7a97384f85160249b8fb3a42c23ebfa561fd4135  lakefile.toml
582a63f8f9c5128067b688778c1051cf1464c3ca9d57b9325025c051c29b774a  lean-toolchain
965e18bf0470b47e6658bc245f943b6e8e8ca62c00743da41c04fac9e79114b7  verify_cauchy_binet_faddeev.py
3c60cfedc0c019982a58064d9825f9f6a07d996ad94dfc51cb60a76bb706b4fc  SHA256SUMS
```
