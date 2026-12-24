/- Reading edition
Counts bounded integer polynomials and uses bounded integral relations to express a
positive integer multiple of a power of a vanishing polynomial in the given ideal.
-/

import P.SpecialPoints.A.AckermannLinearSystemDegreeBound
import P.SpecialPoints.A.AckermannIterateAndEquivalence
import P.SpecialPoints.A.AlgebraicHeightPropertiesAssembly
import P.SpecialPoints.E.EtaleCriterionViaDifferentials
import P.SpecialPoints.A.AckermannIterationArithmetic
import P.SpecialPoints.E.EffectiveZilberPinkFormulations

set_option autoImplicit false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
noncomputable section
namespace PureShimuraBounds2.baseError
open MvPolynomial Matrix Setup6 K K.EqualityExpansion
open AlgebraicHeight (alg_bound_mono of_int_cast_abs_le bounded_zero3 bounded_sum4 bounded_prod3 bounded_mul6 permutation_expansion_mono boundedPoly_prod support_card_and_exponent_bounds)
open scoped Classical
variable {σ κ : Type} [Fintype σ] [Fintype κ] {R j k : ℕ}

theorem hAll2 (b : ScaleAtLeast65536 R) (h : k ≤ 16384 := by omega) : AlgebraicHeight.scale2^[k] (A j R) ≤ A (j + 1) R := (AlgebraicHeight.iterate_le_A_one_of_large (hundred_le_lam b) h).trans_eq A_succ_eq.symm
omit [Fintype σ] in
theorem integer_poly_size_iff_coeff_bound (b : ScaleAtLeast65536 R) {P : MvPolynomial σ ℤ} : SizeAtMost2 R P ↔ productCoeff R P := and_congr_right' (forall_congr' fun m =>
  ⟨fun h => of_int_cast_abs_le (K := ℤ) h (le_trans (by norm_num) b), fun h =>
    ((algebraic_height_properties R _ (height_bound_map (Int.castRingHom ℂ) h)).2.2.2.2.2.2 (P.coeff m) (Rat.cast_intCast _).symm).2⟩)
theorem finite_and_card_le_of_sizeAtMost (b : ScaleAtLeast65536 R) (n : Fintype.card σ ≤ R) {S : Set (MvPolynomial σ ℤ)} (h : ∀ P ∈ S, SizeAtMost2 R P) : Finite S ∧ Nat.card S ≤ A 3 R := by
  have i : Function.Injective fun (P : S) (u : σ → Fin (R + 1)) => (⟨P.1.coeff (Finsupp.equivFunOnFinite.symm fun i => u i),
      Finset.mem_Icc.2 (abs_le.1 ((h P P.2).2 _))⟩ : Finset.Icc (-R : ℤ) R) := fun P Q e => Subtype.ext (MvPolynomial.ext _ _ fun m => by
    by_cases c : ∀ i, m i < R + 1
    · simpa using congrFun e fun i => ⟨m i, c i⟩
    have : ∀ P : S, P.1.coeff m = 0 := fun P => notMem_support_iff.1 fun q => c fun i => Nat.lt_succ_of_le
      ((monomial_le_degreeOf i q).trans ((degreeOf_le_totalDegree _ _).trans (h P P.2).1))
    rw [this, this])
  refine ⟨.of_injective _ i, (Nat.card_le_card_of_injective _ i).trans ?_⟩
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, Int.card_Icc, Fintype.card_fin]
  have o : R + 1 ≤ A 1 R := ad b (j := 0) le_rfl (constantLift b (a := 1) (by norm_num))
  exact scale2 b (.trans (by omega) (ad b o (standardProductBasis le_rfl))) (scale2 b o (standardProductBasis n))
omit [Fintype σ] in
theorem ratio_scalar_descends (hInput31 : boundedIntegralKernelStatement) (b : ScaleAtLeast65536 R) (n : Fintype.card κ ≤ R) {v : κ → MvPolynomial σ ℚ} (h : ∀ t m, flagWeightsSatisfy R ((v t).coeff m)) {x : κ → ℚ}
    (e : ∑ t, x t • v t = 0) {t₀ : κ} (z : x t₀ ≠ 0) : ∃ y : κ → ℤ, (∀ t, |y t| ≤ A 1 R) ∧ y t₀ < 0 ∧ ∑ t, (y t : ℚ) • v t = 0 := by
  have i : ∀ x : κ → ℚ, (∀ l ∈ Set.range fun m t => ((v t).coeff m : ℂ), l ⬝ᵥ (fun i => (x i : ℂ)) = 0) ↔ ∑ t, x t • v t = 0 := fun x => by
    rw [Set.forall_mem_range, MvPolynomial.ext_iff]
    refine forall_congr' fun m => ?_
    simp only [dotProduct, coeff_sum, coeff_smul, smul_eq_mul, show (0 : MvPolynomial σ ℚ).coeff m = 0 from rfl, mul_comm (x _)]
    norm_cast
  obtain ⟨y, ⟨hYSpec27, y2⟩, hZeroSupport⟩ := (hInput31 κ R _ b n (by rintro _ ⟨m, rfl⟩ j; exact height_bound_map (Rat.castHom ℂ) (h j.1 m))).2 (X t₀)
    ((totalDegree_X t₀).trans_le (le_trans (by norm_num) b)) ⟨x, (i x).2 e, by simpa using z⟩
  obtain ⟨y, rfl⟩ : ∃ w : κ → ℤ, y = fun t => (w t : ℚ) := ⟨_, funext fun t => (Rat.coe_int_num_of_den_eq_one (y2 t).1).symm⟩
  replace y2 : ∀ t, |y t| ≤ A 1 R := fun t => by exact_mod_cast (show |(y t : ℚ)| ≤ A 1 R from (y2 t).2)
  obtain c | c := lt_or_gt_of_ne (show y t₀ ≠ 0 by simpa using hZeroSupport)
  exacts [⟨y, y2, c, (i _).1 hYSpec27⟩, ⟨-y, by simpa using y2, neg_neg_of_pos c, by simpa using (i _).1 hYSpec27⟩]
theorem exists_bounded_integral_ideal_identity (hInput31 : boundedIntegralKernelStatement) (B : ScaleAtLeast65536 R) (n : Fintype.card σ ≤ R) (n' : Fintype.card κ ≤ R) {f : κ → MvPolynomial σ ℤ} {b : MvPolynomial σ ℤ}
    (h : ∀ i, SizeAtMost2 R (f i)) (h' : SizeAtMost2 R b) (v : ∀ x : σ → ℂ, (∀ i, aeval x (f i) = 0) → aeval x b = 0) : ∃ N e : ℕ, 0 < N ∧ N ≤ A 8 R ∧ e ≤ A 8 R ∧
      ∃ c : κ → MvPolynomial σ ℤ, (∀ i, SizeAtMost2 (A 8 R) (c i)) ∧ N * b ^ e = ∑ i, c i * f i := by
  have o : ∀ {j}, 1 ≤ A j R := constantLift B (by norm_num)
  let q : MvPolynomial σ ℤ →+* MvPolynomial σ ℚ := map (algebraMap ℤ ℚ)
  have hQInjective : Function.Injective q := map_injective _ Int.cast_injective
  have qs : ∀ P, SizeAtMost2 R P → productCoeff R (q P) := fun P s => ⟨(Finset.sup_mono (support_map_subset _ _)).trans s.1, fun m =>
    (congrArg (flagWeightsSatisfy R) (coeff_map (algebraMap ℤ ℚ) P m)).mpr (height_bound_map (algebraMap ℤ ℚ) (((integer_poly_size_iff_coeff_bound B).1 s).2 m))⟩
  obtain rfl | z := eq_or_ne b 0
  · exact ⟨1, 1, one_pos, o, o, 0, fun _ => ⟨by simp, by simp⟩, by simp⟩
  have r : R + 1 ≤ A 1 R := ad B (j := 0) le_rfl o
  obtain ⟨c, c1, c2⟩ := bounded_power_repr_of_linear_bound (k := A 2 R) (f := fun i => q (f i)) n ((map_ne_zero_iff q hQInjective).2 z) (fun i => (qs _ (h i)).1) (qs b h').1
    (fun x m => (aeval_map_algebraMap ℚ x b).trans (v x fun i => (aeval_map_algebraMap ℚ x _).symm.trans (m i))) fun M d x s =>
      ((LinearSystem.linear_system_degree_bound_ack (M := M) (b := A 2 R) (constantLift B (j := 1) (by norm_num)) (Fintype.card_option.trans_le ((Nat.succ_le_succ n).trans r))
        (LinearSystem.rank_le_card_rows (Fintype.card_unit.trans_le o) _) (fun i j => (d i j).trans r) ((ack_mono_left _ (by norm_num : 5 ≤ 6)).trans_eq A_succ_eq.symm)).2 x 0
          fun i => by rw [s]; simp).imp fun y a => ⟨a.1, fun j => (a.2 j).trans_eq (mul_one _)⟩
  have u : R * A 2 R ≤ A 3 R := segmentProfile B (standardProductBasis le_rfl) le_rfl
  replace c1 : ∀ i, (c i).totalDegree ≤ A 4 R := fun i => (c1 i).trans (ad B u u)
  have hSupportCardLe : ∀ i, (c i).support.card ≤ A 5 R := fun i => (support_card_and_exponent_bounds (standardProductBasis n) (c1 i)).trans (hAll2 (k := 1) B)
  have hSumCardLe : ∑ i, (c i).support.card ≤ A 6 R := (Finset.sum_le_card_nsmul _ _ _ fun i _ => hSupportCardLe i).trans (segmentProfile B (standardProductBasis n') le_rfl)
  have hPowBound : productCoeff (A 3 R) (q b ^ A 2 R) := by
    have := boundedPoly_prod (R := A 2 R) (s := .range (A 2 R)) (f := fun _ => q b) (standardProductBasis n) (Finset.card_range _).le fun _ _ => permutation_expansion_mono (qs b h') (standardProductBasis le_rfl)
    rw [Finset.prod_const, Finset.card_range] at this
    exact permutation_expansion_mono this (hAll2 B)
  obtain ⟨y, hYSpec27, y2, hZeroSupport⟩ := ratio_scalar_descends (κ := Option (Σ i, (c i).support)) (R := A 7 R) hInput31 (hundred_le_lam B) (by
      simp only [Fintype.card_option, Fintype.card_sigma, Fintype.card_coe]; exact ad B hSumCardLe o)
    (v := fun t => t.elim (q b ^ A 2 R) fun t => monomial t.2.1 1 * q (f t.1)) (x := fun t => t.elim (-1) fun t => (c t.1).coeff t.2) (t₀ := none) (by
      rintro (_ | t) m
      · exact alg_bound_mono (hPowBound.2 m) (up le_rfl)
      · rw [Option.elim_some, coeff_monomial_mul', one_mul]
        split_ifs; exacts [alg_bound_mono ((qs _ (h _)).2 _) (standardProductBasis le_rfl), bounded_zero3 o]) ((sum_option_sigma_smul_monomial _ (fun i => q (f i)) _ _).trans (by
      rw [c2, Option.elim_none, neg_one_smul, neg_add_eq_zero]
      exact Finset.sum_congr rfl fun i _ => congrArg (· * _) ((c i).as_sum.trans (Finset.sum_coe_sort _ _).symm))) (neg_ne_zero.2 one_ne_zero)
  replace hYSpec27 : ∀ t, |y t| ≤ A 8 R := fun t => (hYSpec27 t).trans_eq (congrArg _ A_comp_eq_add)
  replace hZeroSupport := (sum_option_sigma_smul_monomial _ (fun i => q (f i)) _ fun t => (y t : ℚ)).symm.trans hZeroSupport
  refine ⟨(y none).natAbs, A 2 R, Int.natAbs_pos.2 y2.ne, Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (hYSpec27 none)), up le_rfl,
    fun i => ∑ m : (c i).support, monomial m.1 (y (some ⟨i, m⟩)), fun i => ⟨totalDegree_finsetSum_le fun m _ =>
      (totalDegree_monomial_le _ _).trans ((le_totalDegree m.2).trans (up (c1 i))), abs_coeff_sum_monomial_le fun _ => hYSpec27 _⟩, hQInjective ?_⟩
  rw [← Int.cast_natCast, Int.ofNat_natAbs_of_nonpos y2.le, map_mul, map_intCast, map_pow, ← zsmul_eq_mul, neg_smul, ← Int.cast_smul_eq_zsmul ℚ,
    neg_eq_of_add_eq_zero_right hZeroSupport]
  simp only [q, map_sum, map_mul, map_monomial, eq_intCast]
theorem rename_and_transform_size_bounds (b : ScaleAtLeast65536 R) (n : Fintype.card σ ≤ R) {P : MvPolynomial σ ℤ} (h : SizeAtMost2 R P) :
    SizeAtMost2 (A 5 R) (rename (Sum.inl : σ → σ ⊕ σ) P) ∧ SizeAtMost2 (A 5 R) (hVDep P) := by
  have o : ∀ {j}, 2 ≤ A j R := constantLift b (by norm_num)
  have n' : Fintype.card (σ ⊕ σ) ≤ A 3 R := up (Fintype.card_sum.trans_le (ad b (j := 0) n n))
  have : ∀ i, productCoeff (A 3 R) (pderiv i P) := fun i => by
    rw [P.as_sum, map_sum]
    refine permutation_expansion_mono (AlgebraicHeight.poly_bound_sum_monomials (R := A 2 R) (up ((support_card_and_exponent_bounds n h.1).trans (hAll2 (j := 0) (k := 1) b))) fun m q => (integer_poly_size_iff_coeff_bound (hundred_le_lam b)).1 ?_) (hAll2 b)
    have l := (le_totalDegree q).trans h.1
    rw [pderiv_monomial]
    refine ⟨(totalDegree_monomial_le _ _).trans (standardProductBasis ((Finsupp.degree_mono tsub_le_self).trans l)), fun a => ?_⟩
    rw [coeff_monomial]
    split_ifs
    · rw [abs_mul, Nat.abs_cast]
      exact (mul_le_mul (h.2 m) (Int.ofNat_le.2 ((Finsupp.le_degree i m).trans l)) (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
        ((Nat.cast_mul R R).ge.trans (Int.ofNat_le.2 (segmentProfile b (j := 1) (standardProductBasis le_rfl) (standardProductBasis le_rfl))))
    · simp
  exact ⟨(integer_poly_size_iff_coeff_bound (hundred_le_lam b)).2 (permutation_expansion_mono (AlgebraicHeight.boundedPoly_rename Sum.inl_injective ((integer_poly_size_iff_coeff_bound b).1 h)) (standardProductBasis le_rfl)), (integer_poly_size_iff_coeff_bound (hundred_le_lam b)).2 (permutation_expansion_mono
    (AlgebraicHeight.poly_bound_sum_monomials (R := A 4 R) (standardProductBasis n) fun i _ => permutation_expansion_mono (AlgebraicHeight.boundedPoly_mul n' (AlgebraicHeight.boundedPoly_rename Sum.inl_injective (this i)) (AlgebraicHeight.poly_bound_X (one_le_two.trans o) _) o)
      (hAll2 b)) (hAll2 b))⟩

end PureShimuraBounds2.baseError
