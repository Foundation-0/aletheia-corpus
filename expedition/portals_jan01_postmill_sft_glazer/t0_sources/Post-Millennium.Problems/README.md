<p align="center">
  <img src="assets/post_millennium_problems_logo.jpg" alt="Post-Millennium Problems — Stratum Research Group" width="700" />
</p>

# Post-Millennium Problems

**Formalization of Post-Millennium Problems in Lean 4 & Mathlib**  
*Developed and maintained by **Stratum Research Group**.*

[![Lean 4](https://img.shields.io/badge/Lean-4-blue.svg)](lean-toolchain)
[![Mathlib4](https://img.shields.io/badge/Mathlib-4-3776AB.svg)](lakefile.toml)
[![Problems](https://img.shields.io/badge/Problems-19%20Targets-2ea44f.svg)](problems/)
[![Organization](https://img.shields.io/badge/Owner-Stratum%20Research%20Group-black.svg)](https://github.com/Stratum-Research-Group/Post-Millennium.Problems)

---

## Overview

Formalization of Post-Millennium Problems in Lean 4, following John Baez's [Post-Millennium Problems](https://johncarlosbaez.wordpress.com/2026/12/21/post-millennium-problems/) series. The repository begins with the quadric cone Weil divisor class group witness (related to algebraic cycles / motives).

> **Note on Baez's rules:** Per John Baez's announcement, a Lean proof alone does not count as a solution to a Post-Millennium Problem; a refereed, human-readable paper accepted by experts is required. This repository formalizes problem statements and supporting/related results in Lean 4.

## Post-Millennium Problems

1. **Langlands Reciprocity and the Grand Riemann Hypothesis** — [`problems/langlands-reciprocity-grand-riemann-hypothesis.md`](problems/langlands-reciprocity-grand-riemann-hypothesis.md) (*Statement formalised in [`LanglandsGRH.lean`](PostMillenniumProblems/NumberTheory/LanglandsGRH.lean) over `LanglandsModel`; `riemannZetaModel`, `grh_riemannZetaModel_iff`, `grh_riemannZetaModel_iff_riemannHypothesis`, `dirichletCharModel`, `dirichletCharModel_reciprocity`, `LanglandsReciprocityOnConvergence`, `langlandsReciprocity_implies_onConvergence`, `dirichletCharModel_reciprocityOnConvergence`, `dirichletCharLFunction_eq_eulerProduct`, `dirichletLZeroSet`, `DirichletGRH`, `dirichletLZeroSet_changeLevel`, `dirichletLZeroSet_eq_primitive`, `dirichletLZeroSet_symm`, `dirichletLZeroSet_symm_general`, `dirichletLZeroSet_symm_self`, `dirichletGRH_inv_iff`, and `dirichletGRH_of_half_le` proved*)
2. **Bloch–Kato Conjecture** — [`problems/bloch-kato.md`](problems/bloch-kato.md) (*Statement shape formalised in [`BlochKato.lean`](PostMillenniumProblems/NumberTheory/BlochKato.lean) over `BlochKatoModel`*)
3. **Grothendieck's Pure Motives** — [`problems/grothendieck-pure-motives.md`](problems/grothendieck-pure-motives.md) (*supporting witness: `WeilDivisorClassGroup QuadricCone ≃+ ZMod 2` proved*)
4. **Confinement and Chiral Symmetry Breaking** — [`problems/confinement-chiral-symmetry-breaking.md`](problems/confinement-chiral-symmetry-breaking.md) (*statement shape formalised; Goldstone count proved*)
5. **The Zeroth Law of Turbulence** — [`problems/zeroth-law-of-turbulence.md`](problems/zeroth-law-of-turbulence.md) (*statement shape formalised; energy-dissipation lemmas proved*)
6. **Geography and Botany of Smooth 4-Manifolds** — [`problems/smooth-4-manifolds-geography-botany.md`](problems/smooth-4-manifolds-geography-botany.md) (*statement shape formalised; $\frac{11}{8}$-bound & K3 sharpness proved*)
7. **Which Computational Universe Do We Live In?** — [`problems/p-vs-np-successor.md`](problems/p-vs-np-successor.md) (*Statement formalised in [`PvsNPSuccessor.lean`](PostMillenniumProblems/Complexity/PvsNPSuccessor.lean), [`PolyTime.lean`](PostMillenniumProblems/Complexity/PolyTime.lean), [`Circuits.lean`](PostMillenniumProblems/Complexity/Circuits.lean), and [`Simulation.lean`](PostMillenniumProblems/Complexity/Simulation.lean): `ImpagliazzoModel`, `Algorithmica`–`Cryptomania`, `impagliazzo_five_worlds_exhaustive`, `impagliazzo_five_worlds_pairwise_disjoint`, `NPNotInPPoly`, `PNeNP`, `exists_hard_boolean_function`, `shannon_circuit_lower_bound`, `shannon_depth_lower_bound`, `np_not_in_ppoly_implies_p_ne_np`, `InP`, `InNP`, `InPPoly`, `inP_subset_inPPoly`, `tm2ComplexityModel`, `tm2_np_not_in_ppoly_implies_p_ne_np`, `InFP`, `TM2HasAvgCaseNP`, `TM2HasOWF`, `tm2_not_avgCaseNP_implies_pNeNP`, and `tm2ImpagliazzoModel`*)
8. **Novikov Conjecture** — [`problems/novikov-conjecture.md`](problems/novikov-conjecture.md) (*statement shape formalised in [`NovikovConjecture.lean`](PostMillenniumProblems/Topology/NovikovConjecture.lean)*)
9. **Smooth Poincaré Conjecture in Dimension 4** — [`problems/smooth-poincare-4d.md`](problems/smooth-poincare-4d.md) (*`SmoothPoincare4DStandard` formalised via `Homeomorph` and `Diffeomorph` on `S⁴` in [`Smooth4Manifolds.lean`](PostMillenniumProblems/Topology/Smooth4Manifolds.lean)*)
10. **Lonely Runner Conjecture** — [`problems/lonely-runner.md`](problems/lonely-runner.md) (*statement formalised in [`LonelyRunner.lean`](PostMillenniumProblems/Combinatorics/LonelyRunner.lean); `lonelyRunner_one`, `lonelyRunner_two`, `exists_rat_of_exists_real`, `exists_rat_bounded`, `lonelyRunner_rational_cert`, `lonelyRunner_three_bounded` (a `k = 3` instance at `q = 12`), and `lonelyRunner_seven_le_10` (`k = 7` for injective `1 ≤ v i ≤ 10`) proved*)
11. **Union-Closed Sets Conjecture (Frankl)** — [`problems/union-closed-sets.md`](problems/union-closed-sets.md) (*statement formalised in [`UnionClosedSets.lean`](PostMillenniumProblems/Combinatorics/UnionClosedSets.lean); `frankl_of_singleton_mem` and `frankl_of_pair_mem` proved, along with elementary small-cardinality and empty-universe cases*)
12. **Collatz Conjecture** — [`problems/collatz.md`](problems/collatz.md) (*statement formalised in [`Collatz.lean`](PostMillenniumProblems/NumberTheory/Collatz.lean); `collatz_cycle_three`, `collatz_verified_le_50`, `collatz_verified_le_100` via `collatz_range_extend`, and `collatz_pow_two` proved*)
13. **Hadwiger-Nelson Problem** — [`problems/hadwiger-nelson.md`](problems/hadwiger-nelson.md) (*$4 \le \chi(\mathbb{R}^2, 1) \le 7$ proved in [`HadwigerNelson.lean`](PostMillenniumProblems/Combinatorics/HadwigerNelson.lean) and [`G449.lean`](PostMillenniumProblems/Combinatorics/G449.lean): `not_three_colorable`, `seven_colorable`, `five_le_of_finite_non_four_colorable`, `checkRUP` / `checkRUP_unsat`, `checkDRAT` / `checkDRAT_unsat`, `ζ₄₂` / `phi42_root` / `embedZ42` / `z42NormSqEq49Sq` / `unitDist_embedZ42_of_normSqEq`, and `g449Coeffs` / `g449Points` / `g449_five_le_chromatic`*)
14. **Fermat's Last Theorem** — [`problems/fermats-last-theorem.md`](problems/fermats-last-theorem.md) (*solved 1995; reduction to odd primes `flt_of_four_and_odd_prime` and `flt_of_odd_prime` proved in [`FermatLastTheorem.lean`](PostMillenniumProblems/NumberTheory/FermatLastTheorem.lean)*)
15. **Matrix Multiplication Exponent ($\omega = 2$)** — [`problems/matrix-multiplication-exponent.md`](problems/matrix-multiplication-exponent.md) (*open, best bound $< 2.372$; `MatMulRank`, `matrixMulExponent`, `MatrixMultiplicationConjecture`, `strassenMul_eq_mul`, `matMulRank_two_seven`, `matMulRank_mono`, `matMulRank_mul`, `matMulRank_pow_two`, `matrixMulExponent_le_log2_7`, `matrixMulExponent_lt_three`, `matMulRank_ge_sq`, `two_le_matrixMulExponent`, and `matrixMulExponent_bounds` ($2 \le \omega \le \log 7 / \log 2 < 3$ over a field formalised; current record $2.372$ not formalised) in [`MatrixMultiplication.lean`](PostMillenniumProblems/Complexity/MatrixMultiplication.lean)*)
16. **Hadwiger's Conjecture** — [`problems/hadwigers-conjecture.md`](problems/hadwigers-conjecture.md) (*open for $k = 5, 6$; `hadwiger_two`, `odd_cycle_of_odd_closed_walk`, and `hadwiger_three` proved in [`HadwigerConjecture.lean`](PostMillenniumProblems/Combinatorics/HadwigerConjecture.lean); distinct from row 13*)
17. **Kakeya Conjecture** — [`problems/kakeya-conjecture.md`](problems/kakeya-conjecture.md) (*solved in $\mathbb{R}^3$ by Wang–Zahl, Feb 2025; statement formalised using Mathlib's `dimH` in [`Kakeya.lean`](PostMillenniumProblems/Analysis/Kakeya.lean), with `kakeya_conjecture_one`, `dimH_kakeya_le`, `one_le_dimH_kakeya`, and `kakeya_dimH_bounds` ($1 \le \dim_H K \le n$ for $n \ge 1$) proved; [`MinkowskiKakeya.lean`](PostMillenniumProblems/Analysis/MinkowskiKakeya.lean) defines `lowerMinkowskiDim` and proves `lowerMinkowskiDim_le_two` and `lowerMinkowskiDim_eq_two_of_log_bound`; [`CordobaTube.lean`](PostMillenniumProblems/Analysis/CordobaTube.lean) proves `volume_two_slab_eq`, `volume_thickening_seg_ge`, `volume_thickening_seg_le`, `integral_sq_sum_indicators`, `l2_tube_bound_of_hypotheses`, `gridDir_unit`, `gridDir_det_ne_zero`, `gridDir_ang_sum`, `kakeya_thickening_log_bound`, and `kakeya_lowerMinkowskiDim_eq_two` ($\dim_M K = 2$ for planar Kakeya sets; a box-counting result, does not imply `KakeyaConjecture 2`)*)
18. **Inscribed Square Problem** — [`problems/inscribed-square.md`](problems/inscribed-square.md) (*open in general; `InscribedSquareConjecture` and `SnirelmanTheorem` formalised in [`InscribedSquare.lean`](PostMillenniumProblems/Geometry/InscribedSquare.lean), with `isSquare_unit`, `isSquare_rot90`, `isSquare_rev`, `isSquare_translate`, `isSquare_scale`, `unitCircle_has_inscribed_square`, and `inscribedSquareConjecture_implies_snirelman` proved*)
19. **Bunkbed Conjecture** — [`problems/bunkbed-conjecture.md`](problems/bunkbed-conjecture.md) (*refuted, PNAS 2025; all-random `BunkbedConjecture` and fixed-post `BunkbedConjectureFixedPosts` formalised in [`BunkbedConjecture.lean`](PostMillenniumProblems/Combinatorics/BunkbedConjecture.lean) and [`BunkbedFactorisation.lean`](PostMillenniumProblems/Combinatorics/BunkbedFactorisation.lean), and [`H54DP.lean`](PostMillenniumProblems/Combinatorics/H54DP.lean), and [`H54Correctness.lean`](PostMillenniumProblems/Combinatorics/H54Correctness.lean) via `connProb` and `connProbFixedPosts`, with `connProb_self`, `connProb_nonneg`, `connProb_le_one`, `connProb_symm`, `bunkbed_eq_vertices`, `connProb_factor_of_disjoint_edges`, `reachable_cut_vertex_iff`, `connProb_cut_vertex`, `connProb_split_edge`, `reachable_insert_edge_iff_contract`, `h54_edge_count`, `bell5_eq_52`, and `h54_spoke_count_eq` proved, with `#eval` mass conservation `2^130` and exact gap*)

![Post-Millennium Problems](post-millennium-matrix.png)

### Supporting Formalizations

- **Weil Divisor Class Group of the Quadric Cone** — [`problems/weil-divisor-class-group-quadric-cone.md`](problems/weil-divisor-class-group-quadric-cone.md) (*proved*)

## Contents

- `PostMillenniumProblems/AlgebraicGeometry/DedekindDivisor.lean` — Codimension-one cycles and principal divisors on Dedekind domains (vendored from `3453-315h/mathlib4` branch `feat/codim-one-regular`, commit `3d2909052`).
- `PostMillenniumProblems/AlgebraicGeometry/RegularInCodimOne.lean` — Regularity in codimension one (`IsRegularInCodimensionOne`) and `WeilDivisorClassGroup` (vendored from `3453-315h/mathlib4` branch `feat/codim-one-regular`, commit `3d2909052`).
- `PostMillenniumProblems/AlgebraicGeometry/QuadricCone.lean` — The quadric cone $z^2 = xy$ over $\mathbb{Q}$, realised as the subring of $\mathbb{Q}[u, v]$ fixed by the sign involution $(u, v) \mapsto (-u, -v)$, together with its Weil divisor class group.
- `problems/weil-divisor-class-group-quadric-cone.md` — Problem statement, status, and remaining obligations for the quadric cone.

## Status

In `PostMillenniumProblems/AlgebraicGeometry/QuadricCone.lean`:

- **Proved (`sorry`-free):**
  - `mem_quadricCone_iff_fixed`: membership in `QuadricCone` is equivalence to invariance under `coneSignInv` ($(u, v) \mapsto (-u, -v)$).
  - `IsIntegrallyClosed QuadricCone` and `IsRegularInCodimensionOne QuadricCone`.
  - `coneP_isPrime`, `mem_coneP_iff`, `coneP_not_isPrincipal`, `coneP_height_eq_one`.
  - `regularPrincipalDivisor_coneX` and `two_smul_coneP_eq_zero`: $2 \cdot [\mathrm{coneP}] = 0$ in `WeilDivisorClassGroup QuadricCone`.
  - `regularPrincipalDivisor_eq_zero_imp_const`: a rational function on `QuadricCone` with trivial principal divisor is a nonzero constant in $\mathbb{Q}^\times$.
  - `nontrivial_weilDivisorClassGroup_quadricCone`: `Nontrivial (WeilDivisorClassGroup QuadricCone)`.
  - `coneX_not_mem_of_ne_coneP`: `coneP` is the unique height-1 prime of `QuadricCone` containing `coneX`.
  - `neg_coneP_class`: `-[coneP] = [coneP]` in `WeilDivisorClassGroup QuadricCone`.
  - `coneT`, `coneT_sq`, `coneTLoc`, `coneTLoc_sq`: `t = z / x` in `FractionRing QuadricCone` and `Localization.Away coneX` with `t² * x = y`.
  - `polyAwayToConeAway_surjective`, `polyToConeAway_injective`, `polyAwayToConeAway_injective`, `locAwayConeXEquivPolyAway`, `uniqueFactorizationMonoid_locAwayConeX`: `Localization.Away coneX ≃+* Localization.Away Polynomial.X` (over `Polynomial ℚ`), so `Localization.Away coneX` is a UFD.
  - `class_eq_zsmul_coneP` and `weilDivisorClassGroup_quadricCone_equiv_zmod2`: `WeilDivisorClassGroup QuadricCone ≃+ ZMod 2`.

## Building

```bash
lake exe cache get
lake build
```

## Attribution

The Lean 4 formalization in this repository was developed with AI assistance and reviewed by the author.
