/- Reading edition
Builds the rational linear map sending a symmetric matrix to its quadratic values,
characterizes weight compatibility through it, constructs dual bases over ℚ and ℂ, and
proves monomial ratios lie in generated fields.
-/

import P.MixedShimura.W.WeightedMonomialsAndQuadraticGradings

set_option autoImplicit false
noncomputable section
namespace MixedShimura2.C
open Matrix Complex Siegel2 Filter Topology MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
variable {M : ℕ} {𝔲 : Sub r}
open Finsupp (degree mapDomain)

def quadraticValueMap (r : ℕ) : ReducedFourVertexData r ℚ →ₗ[ℚ] UpperIndex r → ℚ where
  toFun := countable_algebraicClosure_rat
  map_add' S S' := funext fun o => by simp [countable_algebraicClosure_rat, add_mulVec]
  map_smul' a S := funext fun o => by simp [countable_algebraicClosure_rat, smul_mulVec]
def rationalWeightForm (β : PreservesUpper g r M →₀ ℕ) : ReducedFourVertexData r ℚ →ₗ[ℚ] ℚ := Fintype.linearCombination ℚ (fun o => (rowSchedule β o : ℚ)) ∘ₗ quadraticValueMap r
theorem form_apply_eq_wt (β : PreservesUpper g r M →₀ ℕ) (S : ReducedFourVertexData r ℚ) : rationalWeightForm β S = wt (countable_algebraicClosure_rat S) β := by
  rw [rationalWeightForm, LinearMap.comp_apply, Fintype.linearCombination_apply, wt_apply]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
theorem isWeightCompatible_iff_form {β β' : PreservesUpper g r M →₀ ℕ} : IsWeightCompatible 𝔲 β β' ↔ degree β = degree β' ∧ ∀ S ∈ 𝔲, rationalWeightForm β S = rationalWeightForm β' S :=
  and_congr_right' (forall₂_congr fun S _ => by rw [form_apply_eq_wt, form_apply_eq_wt, ← sum_mul_eq_weight, ← sum_mul_eq_weight]; rfl)
theorem exists_dual_basis_rat (Z : coefficientSpace g r M 𝔲) : ∃ S : Fin (Module.finrank ℚ 𝔲) → ReducedFourVertexData r ℚ, (∀ j, S j ∈ 𝔲) ∧
    (∀ i j, rationalWeightForm (Z.β i) (S j) - rationalWeightForm (Z.β' i) (S j) = if i = j then 1 else 0) ∧
    ∀ A ∈ 𝔲, A = ∑ j, (rationalWeightForm (Z.β j) A - rationalWeightForm (Z.β' j) A) • S j := by
  let e := (LinearMap.pi fun i => (rationalWeightForm (Z.β i) - rationalWeightForm (Z.β' i)) ∘ₗ 𝔲.subtype).linearEquivOfInjective
    ((injective_iff_map_eq_zero _).2 fun A h => Subtype.ext (Z.ind A A.2 fun i => isWeightCompatible_iff_form.2 ⟨Z.deg i, fun S m =>
      LinearMap.eqOn_span (by rintro _ rfl; exact sub_eq_zero.1 (congrFun h i)) m⟩)) (by simp)
  refine ⟨fun j => e.symm (Pi.single j 1), fun j => (e.symm _).2, fun i j =>
    (congrFun (e.apply_symm_apply (Pi.single j 1)) i).trans (Pi.single_apply _ _ _), fun A h => ?_⟩
  have := congrArg (fun x => 𝔲.subtype (e.symm x)) (pi_eq_sum_univ' (e ⟨A, h⟩))
  simp only [map_sum, map_smul, LinearEquiv.symm_apply_apply] at this
  exact this
theorem exists_complex_dual_basis (Z : coefficientSpace g r M 𝔲) : ∃ S : Fin (Module.finrank ℚ 𝔲) → CoordinateFamily r, (∀ A, A ∈ baseChangeSubmodule ℂ 𝔲 ↔ ∃ a : _ → ℂ, ∑ j, a j • S j = A) ∧
    ∀ (a : _ → ℂ) i, complexWeightForm (Z.β i) (∑ j, a j • S j) = a i + complexWeightForm (Z.β' i) (∑ j, a j • S j) := by
  obtain ⟨S, h1, h2, h3⟩ := exists_dual_basis_rat Z
  refine ⟨fun j => (2 : ℂ) • (S j).map Rat.cast, fun A => ⟨fun h => ?_, ?_⟩, fun a i => ?_⟩
  · refine (Submodule.mem_span_range_iff_exists_fun ℂ).1 (Submodule.span_le.2 ?_ h)
    rintro _ ⟨B, hB, rfl⟩
    refine (Submodule.mem_span_range_iff_exists_fun ℂ).2 ⟨fun j => (rationalWeightForm (Z.β j) B - rationalWeightForm (Z.β' j) B : ℚ) / 2, ?_⟩
    conv_rhs => rw [h3 B hB]
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Rat.cast_sum, Rat.cast_mul]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rintro ⟨a, rfl⟩
    exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, h1 j, rfl⟩))
  · simp only [map_sum, map_smul, gradingOf_ratCast, ← form_apply_eq_wt, sub_eq_iff_eq_add.1 (h2 _ _), smul_eq_mul]
    simp [add_div, mul_add, Finset.sum_add_distrib, apply_ite (Rat.cast : ℚ → ℂ), ite_div]
theorem monomial_ratio_mem_ratioField (D : AsympMonotone g r M 𝔲) (K : Subfield ℂ) {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) {β β' : PreservesUpper g r M →₀ ℕ}
    (k : IsWeightCompatible 𝔲 β β') : normExponent (co M T) β / normExponent (co M T) β' ∈ kerFixedField K (D.θ T) := by
  obtain ⟨γ, e, j, j', n0, k⟩ := pairSet (D.gen T h) k
  rw [← mul_div_mul_right _ _ n0, (k _).1, (k _).2, ← Finset.prod_div_distrib]
  exact prod_mem fun i _ => ratio_mem_ratioField K (D.θ T) _ _
theorem is_algebraic_coordinate_ratio (D : AsympMonotone g r M 𝔲) (Z : coefficientSpace g r M 𝔲) {K E : Subfield ℂ} {T : CoordinateFamily (g + r)} (h : T ∈ Z.CoordPolynomial)
    (le : kerFixedField K (D.θ T) ≤ E) (m : ∀ i, normExponent (co M T) (Z.β i) / normExponent (co M T) (Z.β' i) ∈ E) (k₀ k : PreservesUpper g r M) :
    IsAlgebraic E (co M T k / co M T k₀) := by
  obtain ⟨S, -, -, h3⟩ := exists_dual_basis_rat Z
  obtain ⟨N, hPos13, a, ha⟩ := exists_common_denominator29 fun j => countable_algebraicClosure_rat (S j) k.1 - countable_algebraicClosure_rat (S j) k₀.1
  have := le (monomial_ratio_mem_ratioField D K h.1
    (β := Finsupp.single k N + ∑ i, ((a i).toNat • Z.β' i + (-a i).toNat • Z.β i))
    (β' := Finsupp.single k₀ N + ∑ i, ((a i).toNat • Z.β i + (-a i).toNat • Z.β' i)) (isWeightCompatible_iff_form.2 ⟨by
      simp only [map_add, map_sum, map_nsmul, Finsupp.degree_single, Z.deg], fun A hA => by
      have e : ∀ o, countable_algebraicClosure_rat A o = ∑ j, (rationalWeightForm (Z.β j) A - rationalWeightForm (Z.β' j) A) * countable_algebraicClosure_rat (S j) o := fun o => by
        have := congrFun (congrArg (quadraticValueMap r) (h3 A hA)) o
        simp only [map_sum, map_smul, Finset.sum_apply] at this
        exact this
      simp only [form_apply_eq_wt, map_add, map_sum, map_nsmul, wt_single, nsmul_eq_mul] at e ⊢
      rw [e k.1, e k₀.1, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have : ((a j).toNat : ℚ) - (-a j).toNat = a j := by exact_mod_cast Int.toNat_sub_toNat_neg (a j)
      linear_combination (wt (countable_algebraicClosure_rat A) (Z.β' j) - wt (countable_algebraicClosure_rat A) (Z.β j)) * (this.trans (ha j))⟩))
  simp only [monomial_add3, monomial_finset_sum, weighted_monomial_nsmul, monomial_single] at this
  rw [mul_div_mul_comm, ← div_pow, ← Finset.prod_div_distrib] at this
  refine .of_pow hPos13 (is_algebraic_of_mem2 ?_)
  have n0 := Finset.prod_ne_zero_iff.2 fun i (_ : i ∈ Finset.univ) => div_ne_zero
    (mul_ne_zero (pow_ne_zero (a i).toNat (h.2 i).2) (pow_ne_zero (-a i).toNat (h.2 i).1))
    (mul_ne_zero (pow_ne_zero (a i).toNat (h.2 i).1) (pow_ne_zero (-a i).toNat (h.2 i).2))
  rw [← mul_div_cancel_right₀ (_ ^ N) n0]
  refine div_mem this (prod_mem fun i _ => ?_)
  rw [mul_div_mul_comm, ← div_pow, ← div_pow, ← inv_div (monomialMap _ _ _) (monomialMap Z.β' _ _)]
  exact mul_mem (pow_mem (inv_mem (m i)) _) (pow_mem (m i) _)
theorem exists_coordinate_chart_cover (hyPolar : ∀ S ∈ 𝔲, S.IsSymm) (c : UpperIndex r → LayeredIndex g M) : ∃ Z : coefficientSpace g r M 𝔲, ∀ T ∈ siegelBlockMatrices g r,
    (∀ o, co M T (o, c o) ≠ 0) → T ∈ Z.CoordPolynomial := by
  obtain ⟨ψ, hψ⟩ := (quadraticValueMap r ∘ₗ 𝔲.subtype).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot'.2 fun A h => Subtype.ext (eq_zero_of_symmetric_weights_eq_zero (hyPolar _ A.2) h))
  let e := (Module.finBasis ℚ 𝔲).equivFun
  obtain ⟨N, hPos13, a, ha⟩ := exists_common_denominator29 fun p : _ × UpperIndex r => e (ψ (Pi.single p.2 1)) p.1
  refine ⟨⟨fun i => toGeometricPoint3 c (fun o => (a (i, o)).toNat) + Finsupp.single (none, c none) (∑ o, (-a (i, o)).toNat),
    fun i => toGeometricPoint3 c (fun o => (-a (i, o)).toNat) + Finsupp.single (none, c none) (∑ o, (a (i, o)).toNat),
    fun i => by simp only [lift_apply_eq_sum, map_add, map_sum, Finsupp.degree_single, add_comm], fun S m h => ?_⟩, fun T hT h => ⟨hT, fun i => ?_⟩⟩
  · refine congrArg Subtype.val ((e.map_eq_zero_iff (x := ⟨S, m⟩)).1 (funext fun i => ?_))
    have := (isWeightCompatible_iff_form.1 (h i)).2 S (Submodule.mem_span_singleton_self S)
    rw [form_apply_eq_wt, form_apply_eq_wt, map_add, map_add, wt_single, wt_single, show countable_algebraicClosure_rat S none = 0 by simp [countable_algebraicClosure_rat, pairIndicator, dotProduct],
      mul_zero, mul_zero, add_zero, add_zero, wt_apply, wt_apply, rowSchedule_lift, rowSchedule_lift, ← sub_eq_zero,
      ← Finset.sum_sub_distrib] at this
    rw [← show ψ (countable_algebraicClosure_rat S) = ⟨S, m⟩ from LinearMap.congr_fun hψ ⟨S, m⟩, pi_eq_sum_univ' (countable_algebraicClosure_rat S), map_sum, map_sum,
      Finset.sum_apply]
    refine (mul_eq_zero.1 (Eq.trans ?_ this)).resolve_left (Nat.cast_ne_zero.2 hPos13.ne')
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun o _ => ?_
    have : ((a (i, o)).toNat : ℚ) - (-a (i, o)).toNat = a (i, o) := by exact_mod_cast Int.toNat_sub_toNat_neg _
    rw [← sub_mul, this, ha, map_smul, map_smul, Pi.smul_apply, smul_eq_mul]
    ring
  · constructor <;> exact (monomial_add3 _ _ _).trans_ne (mul_ne_zero
      (monomial_lift_eq_prod _ _ _ ▸ Finset.prod_ne_zero_iff.2 fun o _ => pow_ne_zero _ (h o)) (monomial_single _ _ _ ▸ pow_ne_zero _ (h _)))
theorem analyticAt_monomial_coords (b1 : hBOne) {T : CoordinateFamily (g + r)} (h : T ∈ siegelBlockMatrices g r) (β : PreservesUpper g r M →₀ ℕ) :
    AnalyticAt ℂ (fun x : Fin (g + r) → Fin (g + r) → ℂ => normExponent (co M (Matrix.of x)) β) T := by
  simpa only [eval_monomial_eq_mul, one_mul] using analytic_at_mv_polynomial_eval2 (f := fun x : Fin (g + r) → Fin (g + r) → ℂ => co M (Matrix.of x))
    (fun k => ((b1 g r).1 T h).2.2.1 _) (monomial β 1)

theorem exists_monomial_coordinate_data (l : auxiliaryForms) (b1 : hBOne) (blockSumEmbedding : isBoundedMeasurable2) : AnalyticCurveStatement := by
  intro g r M c 𝒯 hg 𝔲 D
  refine ⟨?_, fun Z T hT => ?_⟩
  · choose Z hDataZ using exists_coordinate_chart_cover (g := g) (M := M) D.symm
    refine ⟨_, Set.finite_range Z, fun T hT => ?_⟩
    choose c hc using ((blockSumEmbedding g r M c 𝒯 hg).off T hT).2
    exact ⟨_, ⟨c, rfl⟩, hDataZ c T hT hc⟩
  obtain ⟨S, h1, h2⟩ := exists_complex_dual_basis Z
  have hyPolar := fun a => isSymm_of_mem_span2 D.symm ((h1 _).2 ⟨a, rfl⟩)
  have key : ∀ x ∈ Z.CoordPolynomial, ∀ a : _ → ℂ, x + idempotent_combination_mul g (∑ j, a j • S j) ∈ Z.Z ↔
      ∀ i, ex (a i) = normExponent (co M x) (Z.β' i) / normExponent (co M x) (Z.β i) := fun x h a =>
    (and_iff_right (corner_shift_mem_and_coord l b1 h.1 (hyPolar a)).1).trans (funext_iff.trans (forall_congr' fun i => by
      change normExponent _ _ = normExponent _ _ ↔ _
      rw [monomial_translate_eq_exp_mul l b1 h.1 (hyPolar a), monomial_translate_eq_exp_mul l b1 h.1 (hyPolar a), h2, add_comm, ex_add, mul_assoc,
        mul_right_inj' (ex_ne_zero _)]
      exact (eq_div_iff (h.2 i).1).symm))
  rw [generated_lie_orbit_eq_grid_translates l D.symm hT.1]
  refine ⟨?_, ?_, fun z => is_algebraic_coordinate_ratio D Z hT le_rfl fun i => ?_, ?_⟩
  · rintro _ ⟨A, m, rfl⟩
    have s := isSymm_of_mem_span2 D.symm m
    exact ⟨(corner_shift_mem_and_coord l b1 hT.1 s).1, fun i => ⟨(monomial_translate_eq_exp_mul l b1 hT.1 s _).trans_ne (mul_ne_zero (ex_ne_zero _) (hT.2 i).1),
      (monomial_translate_eq_exp_mul l b1 hT.1 s _).trans_ne (mul_ne_zero (ex_ne_zero _) (hT.2 i).2)⟩⟩
  · refine (Set.countable_range fun n : _ → ℤ => T + idempotent_combination_mul g (∑ j, (n j + log (normExponent (co M T) (Z.β' j) /
      normExponent (co M T) (Z.β j)) / (2 * Real.pi * I)) • S j)).mono ?_
    rintro _ ⟨⟨A, m, rfl⟩, z⟩
    obtain ⟨a, rfl⟩ := (h1 A).1 m
    choose n hn using fun i => exists_int_sub_eq_of_ex_eq (((key T hT a).1 z i).trans (ex_log_div (div_ne_zero (hT.2 i).2 (hT.2 i).1)).symm)
    exact ⟨n, by simp only [sub_eq_iff_eq_add.1 (hn _)]; rfl⟩
  · rw [show normExponent _ _ / normExponent _ _ = 1 from (div_eq_one_iff_eq (hT.2 i).2).2 (congrFun z.2 i)]
    exact one_mem _
  · let ρ := fun (x : Fin (g + r) → Fin (g + r) → ℂ) i =>
      normExponent (co M (Matrix.of x)) (Z.β' i) / normExponent (co M (Matrix.of x)) (Z.β i)
    have hRhoNeZero : ∀ x ∈ Z.CoordPolynomial, ∀ i, ρ x i ≠ 0 := fun x h i => div_ne_zero (h.2 i).2 (h.2 i).1
    refine ⟨fun x => ∑ j, (log (ρ x j / ρ T j) / (2 * Real.pi * I) + log (ρ T j) / (2 * Real.pi * I)) •
      Matrix.of.symm (S j), Finset.analyticAt_fun_sum _ fun j _ => AnalyticAt.fun_smul (.add (.div_const (.clog
        (.div_const ((analyticAt_monomial_coords b1 hT.1 _).div (analyticAt_monomial_coords b1 hT.1 _) (hT.2 j).1))
        (show ρ T j / ρ T j ∈ _ by rw [div_self (hRhoNeZero T hT j)]; exact one_mem_slitPlane))) analyticAt_const) analyticAt_const, ?_⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_all.2 fun i =>
      ((analyticAt_monomial_coords b1 hT.1 _).continuousAt.eventually_ne (hT.2 i).1).and
        ((analyticAt_monomial_coords b1 hT.1 _).continuousAt.eventually_ne (hT.2 i).2))] with x h h'
    exact ⟨(h1 _).2 ⟨_, rfl⟩, (key x ⟨h, h'⟩ _).2 fun i => by
      rw [ex_add, ex_log_div (div_ne_zero (hRhoNeZero x ⟨h, h'⟩ i) (hRhoNeZero T hT i)), ex_log_div (hRhoNeZero T hT i), div_mul_cancel₀ _ (hRhoNeZero T hT i)]
      rfl⟩

end MixedShimura2.C
