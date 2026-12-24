/- Reading edition
Represents field elements by bounded-degree polynomial fractions and uses coefficient
minors, homogenized relations and localization to encode a nonconstant algebraic witness.
-/

module
public import P.Arithmetic.G.GenericCurveGenusSpecialization

@[expose] public section

noncomputable section
namespace ArithmeticCore.HankelDeterminantsAndCurves
open Polynomial ArithmeticResults.Curves2 IntermediateField

namespace AlgebraicWitnessChart

section Model
variable {k K : Type} [Field k] [Field K] [Algebra k K] {G : k[X][X]} {t y : K}

def aevalGen (t : K) : k[X] →+* k⟮t⟯ := (aeval (AdjoinSimple.gen k t)).toRingHom

theorem algebra_map_eval_at_generator (p : k[X]) : algebraMap k⟮t⟯ K (aevalGen t p) = aeval t p := by
  rw [aevalGen, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ← aeval_algebraMap_apply,
    AdjoinSimple.algebraMap_gen]

theorem aeval_map_eq_bivariate_eval (P : k[X][X]) :
    aeval y (P.map (aevalGen t)) = P.eval₂ (aeval t).toRingHom y := by
  rw [aeval_def, eval₂_map]
  congr 1
  exact RingHom.ext algebra_map_eval_at_generator

theorem aevalGen_injective (ht : Transcendental k t) : Function.Injective (aevalGen (k := k) t) := by
  intro p q h
  have := congrArg (algebraMap k⟮t⟯ K) h
  rw [algebra_map_eval_at_generator, algebra_map_eval_at_generator] at this
  exact (transcendental_iff_injective.mp ht) this

theorem aeval_ne_zero_of_transcendental9 (ht : Transcendental k t) {p : k[X]} (hp : p ≠ 0) : aeval t p ≠ 0 := fun h =>
  hp ((transcendental_iff_injective.mp ht) (h.trans (map_zero _).symm))

theorem finiteDimensional_of_model (hM : importedIsModel G t y) : FiniteDimensional k⟮t⟯ K :=
  Module.finite_of_finrank_pos (hM.natDegree_eq ▸ hM.natDegree_pos)

theorem adjoin_eq_top_of_model (hM : importedIsModel G t y) : adjoin k⟮t⟯ {y} = ⊤ := by
  apply restrictScalars_injective k
  rw [adjoin_adjoin_left, restrictScalars_top, Set.singleton_union]
  exact hM.adjoin_eq

theorem minpoly_degree_eq_model_degree (hM : importedIsModel G t y) : (minpoly k⟮t⟯ y).natDegree = G.natDegree := by
  have := finiteDimensional_of_model hM
  rw [hM.natDegree_eq, ← IntermediateField.adjoin.finrank (IsIntegral.of_finite k⟮t⟯ y),
    adjoin_eq_top_of_model hM, IntermediateField.finrank_top']

theorem eq_zero_of_natDegree_lt (hM : importedIsModel G t y) {P : k[X][X]} (hP : P.natDegree < G.natDegree)
    (h0 : P.eval₂ (aeval t).toRingHom y = 0) : P = 0 := by
  have := finiteDimensional_of_model hM
  have hinj := aevalGen_injective hM.transcendental
  have h1 : aeval y (P.map (aevalGen t)) = 0 := by rw [aeval_map_eq_bivariate_eval]; exact h0
  by_contra hNonzero
  have hne' : P.map (aevalGen t) ≠ 0 := (Polynomial.map_ne_zero_iff hinj).mpr hNonzero
  have := natDegree_le_of_dvd (minpoly.dvd _ _ h1) hne'
  rw [minpoly_degree_eq_model_degree hM, natDegree_map_eq_of_injective hinj] at this
  omega

theorem exists_clear_denominators8 (p : k⟮t⟯[X]) :
    ∃ (P : k[X][X]) (b : k[X]), b ≠ 0 ∧ P.map (aevalGen t) = C (aevalGen t b) * p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨P₁, b₁, hb₁, h₁⟩ := hp
    obtain ⟨P₂, b₂, hb₂, h₂⟩ := hq
    refine ⟨P₁ * C b₂ + P₂ * C b₁, b₁ * b₂, mul_ne_zero hb₁ hb₂, ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, map_C, h₁, h₂, map_mul]
    ring
  | monomial m a =>
    by_cases ha : a = 0
    · exact ⟨0, 1, one_ne_zero, by simp [ha]⟩
    obtain ⟨r, s, hrs⟩ := (mem_adjoin_simple_iff k (a : K)).mp a.2
    have hs : aeval t s ≠ 0 := by
      intro h
      apply ha
      have : (a : K) = 0 := by rw [hrs, h, div_zero]
      exact_mod_cast this
    refine ⟨monomial m r, s, ?_, ?_⟩
    · rintro rfl
      simp at hs
    · rw [Polynomial.map_monomial, C_mul_monomial]
      congr 1
      apply (algebraMap k⟮t⟯ K).injective
      rw [map_mul, algebra_map_eval_at_generator, algebra_map_eval_at_generator, IntermediateField.algebraMap_apply, hrs]
      field_simp

theorem exists_bounded_model_fraction (hM : importedIsModel G t y) (x : K) : ∃ (P : k[X][X]) (b : k[X]), b ≠ 0 ∧
    P.natDegree < G.natDegree ∧ P.eval₂ (aeval t).toRingHom y = aeval t b * x := by
  have := finiteDimensional_of_model hM
  have hint : IsIntegral k⟮t⟯ y := IsIntegral.of_finite _ _
  have hinj := aevalGen_injective hM.transcendental
  have hx : x ∈ Algebra.adjoin k⟮t⟯ {y} := by
    rw [← adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    show x ∈ adjoin k⟮t⟯ {y}
    rw [adjoin_eq_top_of_model hM]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hx
  obtain ⟨p, rfl⟩ := hx
  have hm : (minpoly k⟮t⟯ y).Monic := minpoly.monic hint
  have hm1 : minpoly k⟮t⟯ y ≠ 1 := by
    intro h
    have := minpoly_degree_eq_model_degree hM
    rw [h, natDegree_one] at this
    exact hM.natDegree_pos.ne this
  obtain ⟨P, b, hb, hP⟩ := exists_clear_denominators8 (p %ₘ minpoly k⟮t⟯ y)
  have hb' : aevalGen t b ≠ 0 := (map_ne_zero_iff _ hinj).mpr hb
  refine ⟨P, b, hb, ?_, ?_⟩
  · rw [← natDegree_map_eq_of_injective hinj, hP, natDegree_C_mul hb', ← minpoly_degree_eq_model_degree hM]
    exact natDegree_modByMonic_lt _ hm hm1
  · rw [← aeval_map_eq_bivariate_eval, hP, map_mul, aeval_C, aeval_modByMonic_eq_self_of_root (minpoly.aeval _ _),
      algebra_map_eval_at_generator]
    rfl

theorem model_dvd_after_clearing_denominators (hM : importedIsModel G t y) {H : k[X][X]} (hH : H.eval₂ (aeval t).toRingHom y = 0) :
    ∃ (E : k[X]) (Q : k[X][X]), E ≠ 0 ∧ C E * H = G * Q := by
  have := finiteDimensional_of_model hM
  have hint : IsIntegral k⟮t⟯ y := IsIntegral.of_finite _ _
  have hinj := aevalGen_injective hM.transcendental
  set c := (G.map (aevalGen t)).leadingCoeff with hc
  have hG : G.map (aevalGen t) = C c * minpoly k⟮t⟯ y :=
    eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint)
      (minpoly.dvd _ _ (by rw [aeval_map_eq_bivariate_eval]; exact hM.root))
      (by rw [natDegree_map_eq_of_injective hinj, minpoly_degree_eq_model_degree hM])
  have hc0 : c ≠ 0 := by
    rw [hc, Ne, leadingCoeff_eq_zero, Polynomial.map_eq_zero_iff hinj]
    exact ne_zero_of_natDegree_gt hM.natDegree_pos
  obtain ⟨q, hq⟩ := minpoly.dvd k⟮t⟯ y (p := H.map (aevalGen t)) (by rw [aeval_map_eq_bivariate_eval]; exact hH)
  obtain ⟨Q, E, hE, hQ⟩ := exists_clear_denominators8 (C c⁻¹ * q)
  refine ⟨E, Q, hE, ?_⟩
  apply Polynomial.map_injective _ hinj
  rw [Polynomial.map_mul, Polynomial.map_mul, map_C, hQ, hq, hG]
  have : C c * C c⁻¹ = 1 := by rw [← C_mul, mul_inv_cancel₀ hc0, C_1]
  linear_combination (-(C (aevalGen t E) * minpoly k⟮t⟯ y * q)) * this

end Model


section Algebra
variable {R S : Type} [CommRing R] [CommRing S]

def integralTransform (μ : R[X]) (P : R[X][X]) (b : R[X]) (r : ℕ) : R[X][X] :=
  ∑ i ∈ Finset.range (r + 1), C (C (μ.coeff i)) * P ^ i * C b ^ (r - i)

theorem integralTransform_map (f : R →+* S) (μ : R[X]) (P : R[X][X]) (b : R[X]) (r : ℕ) :
    (integralTransform μ P b r).map (mapRingHom f) = integralTransform (μ.map f) (P.map (mapRingHom f)) (b.map f) r := by
  simp [integralTransform, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow, coeff_map]

def coefficientMinor (P : R[X][X]) (b : R[X]) (j i i₀ : ℕ) : R :=
  (P.coeff j).coeff i * b.coeff i₀ - (P.coeff 0).coeff i₀ * ((C b).coeff j).coeff i

theorem coefficient_minor_map (f : R →+* S) (P : R[X][X]) (b : R[X]) (j i i₀ : ℕ) :
    coefficientMinor (P.map (mapRingHom f)) (b.map f) j i i₀ = f (coefficientMinor P b j i i₀) := by
  simp only [coefficientMinor, coeff_map, coeff_C, coe_mapRingHom, map_sub, map_mul]
  split_ifs <;> simp [coeff_map]

theorem coefficient_minor_constant_mul (c : R) (b : R[X]) (j i i₀ : ℕ) : coefficientMinor (C (C c * b)) b j i i₀ = 0 := by
  simp only [coefficientMinor, coeff_C]
  split_ifs <;> simp
  ring

def bivariateOfCoefficients {n : ℕ} (c : Fin (n + 1) × Fin (n + 1) → R) : R[X][X] :=
  ∑ p : Fin (n + 1) × Fin (n + 1), C (C (c p)) * C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ)

theorem map_bivariate_of_coefficients {n : ℕ} (f : R →+* S) (c : Fin (n + 1) × Fin (n + 1) → R) :
    (bivariateOfCoefficients c).map (mapRingHom f) = bivariateOfCoefficients (fun p => f (c p)) := by
  simp [bivariateOfCoefficients, Polynomial.map_sum]

theorem bivariate_of_coefficient_vector {n : ℕ} {G : R[X][X]} (hG : G.natDegree ≤ n ∧ ∀ i, (G.coeff i).natDegree ≤ n) :
    bivariateOfCoefficients (coeffGrid n G) = G := by
  ext j i
  have hCoeffFormula : ∀ p : Fin (n + 1) × Fin (n + 1),
      ((C (C (coeffGrid n G p)) * C (X ^ (p.1 : ℕ)) * X ^ (p.2 : ℕ) : R[X][X]).coeff j).coeff i =
        if (p.2 : ℕ) = j ∧ (p.1 : ℕ) = i then (G.coeff j).coeff i else 0 := by
    intro p
    rw [coeff_mul_X_pow', ← C_mul, coeff_C]
    by_cases h2 : (p.2 : ℕ) = j
    · subst h2
      simp only [le_refl, ite_true, Nat.sub_self, C_mul_X_pow_eq_monomial, coeff_monomial, true_and, coeffGrid]
      split_ifs with h1 <;> simp_all
    · have hNonzero : ¬ ((p.2 : ℕ) = j ∧ (p.1 : ℕ) = i) := fun h => h2 h.1
      simp only [hNonzero, ite_false]
      split_ifs with h3 h4
      · exact absurd (by omega) h2
      · simp
      · rfl
  simp only [bivariateOfCoefficients, finsetSum_coeff, hCoeffFormula]
  by_cases hj : j ≤ n
  · by_cases hi : i ≤ n
    · rw [Finset.sum_eq_single (⟨⟨i, by omega⟩, ⟨j, by omega⟩⟩ : Fin (n + 1) × Fin (n + 1))]
      · simp
      · rintro ⟨a, b⟩ _ hNonzero
        rw [ite_eq_right_iff]
        rintro ⟨h1, h2⟩
        exact absurd (Prod.ext (Fin.ext h2) (Fin.ext h1)) hNonzero
      · simp
    · rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt ((hG.2 j).trans_lt (by omega))]
      rintro ⟨a, b⟩ _
      rw [ite_eq_right_iff]
      rintro ⟨_, h2⟩
      have := a.isLt
      omega
  · rw [Finset.sum_eq_zero, coeff_eq_zero_of_natDegree_lt (hG.1.trans_lt (by omega)), coeff_zero]
    rintro ⟨a, b⟩ _
    rw [ite_eq_right_iff]
    rintro ⟨h1, _⟩
    have := b.isLt
    omega

def coeffSet4 [DecidableEq R] (P : R[X][X]) : Finset R := P.support.biUnion fun j => (P.coeff j).coeffs

theorem mem_bivariate_coeffs_of_ne_zero [DecidableEq R] {P : R[X][X]} {j i : ℕ} (h : (P.coeff j).coeff i ≠ 0) :
    (P.coeff j).coeff i ∈ coeffSet4 P := by
  refine Finset.mem_biUnion.mpr ⟨j, ?_, coeff_mem_coeffs h⟩
  rw [mem_support_iff]
  rintro h0
  rw [h0, coeff_zero] at h
  exact h rfl

theorem ne_zero_of_mem_bivariate_coeffs [DecidableEq R] {P : R[X][X]} {z : R} (hz : z ∈ coeffSet4 P) : z ≠ 0 := by
  obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hz
  obtain ⟨i, hi, rfl⟩ := mem_coeffs_iff.mp hj
  exact mem_support_iff.mp hi

theorem nonempty_lift_int (f : R →+* S) (p : S[X]) (h : ∀ i, p.coeff i ∈ Set.range f) : ∃ q : R[X], q.map f = p :=
  (mem_lifts p).mp ((lifts_iff_coeff_lifts p).mpr h)

theorem exists_lift_of_coeffs_subset (f : R →+* S) (P : S[X][X]) (h : ∀ j i, (P.coeff j).coeff i ∈ Set.range f) :
    ∃ Q : R[X][X], Q.map (mapRingHom f) = P :=
  nonempty_lift_int (mapRingHom f) P fun j => by
    obtain ⟨q, hq⟩ := nonempty_lift_int f (P.coeff j) (h j)
    exact ⟨q, hq⟩

theorem map_ne_zero_of_unit_coeff [Nontrivial S] (f : R →+* S) {p : R[X]} {m : ℕ} (h : IsUnit (p.coeff m)) :
    p.map f ≠ 0 := fun h0 => (h.map f).ne_zero (by rw [← coeff_map, h0, coeff_zero])

end Algebra

section FractionField3
variable {A k : Type} [CommRing A] [IsDomain A] [Field k] [Algebra A k] [IsFractionRing A k]

def denominatorProduct3 (S : Finset k) : A :=
  ∏ z ∈ S, ((IsLocalization.sec (nonZeroDivisors A) z).1 * (IsLocalization.sec (nonZeroDivisors A) z).2)

theorem chart_denominator_ne_zero {S : Finset k} (hS : ∀ z ∈ S, z ≠ 0) : denominatorProduct3 (A := A) S ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun z hz => mul_ne_zero ?_ (nonZeroDivisors.coe_ne_zero _)
  intro h0
  have := IsLocalization.sec_spec (nonZeroDivisors A) z
  rw [h0, map_zero] at this
  have hs : algebraMap A k (IsLocalization.sec (nonZeroDivisors A) z).2 ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (IsLocalization.sec (nonZeroDivisors A) z).2.prop
  exact mul_ne_zero (hS z hz) hs this

variable (S : Finset k) (hS : ∀ z ∈ S, z ≠ 0) (R : Type) [CommRing R] [Algebra A R]
  [IsLocalization.Away (denominatorProduct3 (A := A) S) R] (h : IsUnit (algebraMap A k (denominatorProduct3 S)))
include hS

theorem lift_injective2 : Function.Injective (IsLocalization.Away.lift (denominatorProduct3 S) h : R →+* k) := by
  unfold IsLocalization.Away.lift
  rw [IsLocalization.lift_injective_iff]
  intro a b
  rw [(IsLocalization.injective R (powers_le_nonZeroDivisors_of_noZeroDivisors (chart_denominator_ne_zero hS))).eq_iff,
    (IsFractionRing.injective A k).eq_iff]

omit hS in
theorem exists_unit_lift_of_mem_chart {z : k} (hz : z ∈ S) :
    ∃ u : R, IsUnit u ∧ IsLocalization.Away.lift (denominatorProduct3 S) h u = z := by
  set a := (IsLocalization.sec (nonZeroDivisors A) z).1
  set s := (IsLocalization.sec (nonZeroDivisors A) z).2
  have hdvd : a * (s : A) ∣ denominatorProduct3 S := Finset.dvd_prod_of_mem _ hz
  have hunit := IsLocalization.Away.algebraMap_isUnit (S := R) (denominatorProduct3 (A := A) S)
  have ha : IsUnit (algebraMap A R a) := isUnit_of_dvd_unit (map_dvd _ ((dvd_mul_right a _).trans hdvd)) hunit
  have hs : IsUnit (algebraMap A R s) := isUnit_of_dvd_unit (map_dvd _ ((dvd_mul_left _ a).trans hdvd)) hunit
  refine ⟨algebraMap A R a * ↑hs.unit⁻¹, ha.mul (Units.isUnit _), ?_⟩
  rw [map_mul, map_units_inv, IsUnit.unit_spec, IsLocalization.Away.lift_eq, IsLocalization.Away.lift_eq,
    ← IsLocalization.sec_spec (nonZeroDivisors A) z, mul_inv_cancel_right₀]
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors s.prop

theorem is_unit_of_lift_mem_chart {u : R} (hu : IsLocalization.Away.lift (denominatorProduct3 S) h u ∈ S) : IsUnit u := by
  obtain ⟨v, hVMem, hvu⟩ := exists_unit_lift_of_mem_chart S R h hu
  rwa [← lift_injective2 S hS R h hvu]

end FractionField3

theorem eval_integralTransform {k K : Type} [Field k] [Field K] [Algebra k K] (μ : k[X]) (P : k[X][X]) (b : k[X]) {r : ℕ}
    (hr : μ.natDegree ≤ r) {t y x : K} (hx : P.eval₂ (aeval t).toRingHom y = aeval t b * x) :
    (integralTransform μ P b r).eval₂ (aeval t).toRingHom y = aeval t b ^ r * aeval x μ := by
  rw [aeval_eq_sum_range' (n := r + 1) (by omega) x, Finset.mul_sum]
  simp only [integralTransform, eval₂_finsetSum, eval₂_mul, eval₂_pow, eval₂_C, hx]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨m, rfl⟩ : ∃ m, r = i + m := ⟨r - i, by simp at hi; omega⟩
  rw [Nat.add_sub_cancel_left, Algebra.smul_def]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C]
  ring

theorem exists_nonzero_coefficient_minor {k : Type} [Field k] {P : k[X][X]} {b : k[X]} (hb : b ≠ 0)
    (h : ∀ c, P ≠ C (C c * b)) : ∃ j i, coefficientMinor P b j i b.natDegree ≠ 0 := by
  by_contra imported_bound_spec
  push Not at imported_bound_spec
  have hi₀ : b.coeff b.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hb
  apply h ((P.coeff 0).coeff b.natDegree / b.coeff b.natDegree)
  ext j i
  have key := imported_bound_spec j i
  rw [coefficientMinor, sub_eq_zero] at key
  have hC : ∀ c : k, (C (C c * b)).coeff j = C c * (C b).coeff j := by
    intro c
    simp only [coeff_C]
    split_ifs <;> simp
  rw [hC, coeff_C_mul, div_mul_eq_mul_div, eq_div_iff hi₀]
  exact key

end AlgebraicWitnessChart

open AlgebraicWitnessChart in
theorem construct_algebraic_witness_chart : AlgebraicWitnessChart := by
  classical
  intro n ℘ _ K _ _ t y hM hnc
  obtain ⟨x, hAlgebraic, hNotInImage⟩ : ∃ x : K, IsAlgebraic (residueFractionField ℘) x ∧ ∀ c, algebraMap _ K c ≠ x := by
    by_contra hcon
    push Not at hcon
    exact hnc ⟨⟨t, hM.transcendental, finiteDimensional_of_model hM⟩, hcon⟩
  obtain ⟨μ, hμ0, hMuRoot⟩ := hAlgebraic
  obtain ⟨P, b, hBUnit, hPdeg, hPx⟩ := exists_bounded_model_fraction hM x
  obtain ⟨E, Q, hENeZero, hModelEq⟩ := model_dvd_after_clearing_denominators hM (H := integralTransform μ P b μ.natDegree)
    (by rw [eval_integralTransform μ P b le_rfl hPx, hMuRoot, mul_zero])
  have hPb : ∀ c, P ≠ C (C c * b) := by
    rintro c rfl
    apply hNotInImage c
    have hb' := aeval_ne_zero_of_transcendental9 hM.transcendental hBUnit
    rw [eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C] at hPx
    exact mul_right_cancel₀ hb' (hPx.trans (mul_comm _ _))
  obtain ⟨j, i, hw⟩ := exists_nonzero_coefficient_minor hBUnit hPb
  set G₀ := genericModelPolynomial ℘ with hG₀
  set d := G₀.natDegree
  have hlc : (G₀.coeff d).coeff (G₀.coeff d).natDegree ≠ 0 :=
    leadingCoeff_ne_zero.mpr (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hM.natDegree_pos))
  set S : Finset (residueFractionField ℘) := coeffSet4 P ∪ coeffSet4 (C b) ∪ coeffSet4 (C μ) ∪ coeffSet4 (C E) ∪
    coeffSet4 Q ∪ {coefficientMinor P b j i b.natDegree, (G₀.coeff d).coeff (G₀.coeff d).natDegree} with hSDef
  have hS : ∀ z ∈ S, z ≠ 0 := by
    intro z hz
    simp only [hSDef, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with (((((h | h) | h) | h) | h) | h | h)
    all_goals first
      | exact ne_zero_of_mem_bivariate_coeffs h
      | (subst h; assumption)
  have hChartUnit := chart_denominator_ne_zero (A := CoefficientRing n ⧸ ℘) hS
  obtain ⟨f, hf⟩ := Ideal.Quotient.mk_surjective (denominatorProduct3 (A := CoefficientRing n ⧸ ℘) S)
  refine ⟨f, fun hfZero2 => hChartUnit ?_, ?_⟩
  · rw [← hf]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hfZero2
  have hChartImageUnit : IsUnit (algebraMap (CoefficientRing n ⧸ ℘) (residueFractionField ℘) (denominatorProduct3 S)) :=
    ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr hChartUnit).isUnit
  have hLocalizationLift := lift_injective2 S hS (Localization.Away (denominatorProduct3 (A := CoefficientRing n ⧸ ℘) S)) hChartImageUnit
  have hrange := fun {z : residueFractionField ℘} (hz : z ∈ S) =>
    exists_unit_lift_of_mem_chart S (Localization.Away (denominatorProduct3 (A := CoefficientRing n ⧸ ℘) S)) hChartImageUnit hz
  have hU := fun {u : Localization.Away (denominatorProduct3 (A := CoefficientRing n ⧸ ℘) S)} (hu : _ ∈ S) =>
    is_unit_of_lift_mem_chart S hS (Localization.Away (denominatorProduct3 (A := CoefficientRing n ⧸ ℘) S)) hChartImageUnit (u := u) hu
  have hLiftEq := IsLocalization.Away.lift_eq (S := Localization.Away (denominatorProduct3 (A := CoefficientRing n ⧸ ℘) S))
    (denominatorProduct3 S) hChartImageUnit
  set ι := IsLocalization.Away.lift (S := Localization.Away (denominatorProduct3 (A := CoefficientRing n ⧸ ℘) S))
    (denominatorProduct3 S) hChartImageUnit
  have hCoeffInRange : ∀ T : (residueFractionField ℘)[X][X], coeffSet4 T ⊆ S → ∀ j i, (T.coeff j).coeff i ∈ Set.range ι := by
    intro T hT j i
    by_cases h0 : (T.coeff j).coeff i = 0
    · exact ⟨0, by rw [map_zero, h0]⟩
    · obtain ⟨u, -, hu⟩ := hrange (hT (mem_bivariate_coeffs_of_ne_zero h0))
      exact ⟨u, hu⟩
  have hr1 : ∀ p : (residueFractionField ℘)[X], coeffSet4 (C p) ⊆ S → ∀ i, p.coeff i ∈ Set.range ι := by
    intro p hp i
    simpa using hCoeffInRange (C p) hp 0 i
  have hPSubset2 : coeffSet4 P ⊆ S := fun z hz => by simp [hSDef, hz]
  have hCbSubset : coeffSet4 (C b) ⊆ S := fun z hz => by simp [hSDef, hz]
  have hCMuSubset : coeffSet4 (C μ) ⊆ S := fun z hz => by simp [hSDef, hz]
  have hCESubset : coeffSet4 (C E) ⊆ S := fun z hz => by simp [hSDef, hz]
  have hQSubset : coeffSet4 Q ⊆ S := fun z hz => by simp [hSDef, hz]
  obtain ⟨P', hP'⟩ := exists_lift_of_coeffs_subset ι P (hCoeffInRange P hPSubset2)
  obtain ⟨Q', hQ'⟩ := exists_lift_of_coeffs_subset ι Q (hCoeffInRange Q hQSubset)
  obtain ⟨b', hb'⟩ := nonempty_lift_int ι b (hr1 b hCbSubset)
  obtain ⟨μ', hμ'⟩ := nonempty_lift_int ι μ (hr1 μ hCMuSubset)
  obtain ⟨E', hEPreimage⟩ := nonempty_lift_int ι E (hr1 E hCESubset)
  obtain ⟨G', hGPrimeSpec4⟩ : ∃ G' : (Localization.Away (denominatorProduct3 (A := CoefficientRing n ⧸ ℘) S))[X][X],
      G' = bivariateOfCoefficients (fun p => algebraMap (CoefficientRing n ⧸ ℘) _ (Ideal.Quotient.mk ℘ (MvPolynomial.X p))) := ⟨_, rfl⟩
  have hG' : G'.map (mapRingHom ι) = G₀ := by
    rw [hGPrimeSpec4, map_bivariate_of_coefficients, hG₀, genericModelPolynomial, bivariateOfCoefficients]
    simp only [hLiftEq]
  have hMapInjective : Function.Injective (Polynomial.map (mapRingHom ι)) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ hLocalizationLift)
  have hRelationLift : C E' * integralTransform μ' P' b' μ.natDegree = G' * Q' := by
    apply hMapInjective
    rw [Polynomial.map_mul, Polynomial.map_mul, map_C, integralTransform_map, coe_mapRingHom, hEPreimage, hμ', hP', hb', hG', hQ',
      hModelEq]
  have hUp : ∀ (p' : (Localization.Away (denominatorProduct3 (A := CoefficientRing n ⧸ ℘) S))[X]) (p : (residueFractionField ℘)[X]),
      p'.map ι = p → p ≠ 0 → coeffSet4 (C p) ⊆ S → IsUnit (p'.coeff p.natDegree) := by
    rintro p' p rfl hp hsub
    apply hU
    rw [← coeff_map]
    have hmem := mem_bivariate_coeffs_of_ne_zero (P := C (p'.map ι)) (j := 0) (i := (p'.map ι).natDegree)
      (by rw [coeff_C_zero]; exact leadingCoeff_ne_zero.mpr hp)
    rw [coeff_C_zero] at hmem
    exact hsub hmem
  have hEUnitUp := hUp E' E hEPreimage hENeZero hCESubset
  have hBUnitUp := hUp b' b hb' hBUnit hCbSubset
  have hμU := hUp μ' μ hμ' hμ0 hCMuSubset
  have hCoeffUnit2 : IsUnit (coefficientMinor P' b' j i b.natDegree) := by
    apply hU
    rw [← coefficient_minor_map, hP', hb']
    simp [hSDef]
  have hCoeffUnit : IsUnit ((G'.coeff d).coeff (G₀.coeff d).natDegree) := by
    apply hU
    rw [show ι ((G'.coeff d).coeff (G₀.coeff d).natDegree) =
      ((G'.map (mapRingHom ι)).coeff d).coeff (G₀.coeff d).natDegree by simp [coeff_map], hG']
    simp [hSDef]
  intro F _ _ K' _ _ G t' y' hGenK hM' hMonicRel hEvalRel
  let φ : CoefficientRing n ⧸ ℘ →+* F :=
    Ideal.Quotient.lift ℘ (MvPolynomial.aeval (coeffGrid n G)).toRingHom (fun p hp => hEvalRel.1 p hp)
  have hφ : ∀ p, φ (Ideal.Quotient.mk ℘ p) = MvPolynomial.aeval (coeffGrid n G) p := fun p => rfl
  have hPhiChartUnit : IsUnit (φ (denominatorProduct3 S)) := by
    rw [← hf, hφ]
    exact hEvalRel.2.isUnit
  have hLiftEq2 := IsLocalization.Away.lift_eq (S := Localization.Away (denominatorProduct3 (A := CoefficientRing n ⧸ ℘) S))
    (denominatorProduct3 S) hPhiChartUnit
  set ψ := IsLocalization.Away.lift (S := Localization.Away (denominatorProduct3 (A := CoefficientRing n ⧸ ℘) S))
    (denominatorProduct3 S) hPhiChartUnit
  have hGMapEq : G'.map (mapRingHom ψ) = G := by
    rw [hGPrimeSpec4, map_bivariate_of_coefficients]
    conv_rhs => rw [← bivariate_of_coefficient_vector (G := G) hMonicRel]
    congr 1
    funext p
    rw [hLiftEq2, hφ, MvPolynomial.aeval_X]
  have hLeadCoeffNe : G.coeff d ≠ 0 := by
    intro h0
    apply (hCoeffUnit.map ψ).ne_zero
    rw [← coeff_map, ← coe_mapRingHom, ← coeff_map, hGMapEq, h0, coeff_zero]
  have hRelationMap : C (E'.map ψ) * integralTransform (μ'.map ψ) (P'.map (mapRingHom ψ)) (b'.map ψ) μ.natDegree =
      G * Q'.map (mapRingHom ψ) := by
    have := congrArg (Polynomial.map (mapRingHom ψ)) hRelationLift
    rwa [Polynomial.map_mul, Polynomial.map_mul, map_C, integralTransform_map, hGMapEq, coe_mapRingHom] at this
  have hEMapUnit := map_ne_zero_of_unit_coeff ψ hEUnitUp
  have hBMapUnit := map_ne_zero_of_unit_coeff ψ hBUnitUp
  have hMuMapUnit := map_ne_zero_of_unit_coeff ψ hμU
  have hEvalEq := congrArg (fun T => T.eval₂ (aeval t').toRingHom y') hRelationMap
  simp only [eval₂_mul, eval₂_C, hM'.root, zero_mul] at hEvalEq
  have hbt := aeval_ne_zero_of_transcendental9 hM'.transcendental hBMapUnit
  set x' := (P'.map (mapRingHom ψ)).eval₂ (aeval t').toRingHom y' / aeval t' (b'.map ψ)
  have hx' : (P'.map (mapRingHom ψ)).eval₂ (aeval t').toRingHom y' = aeval t' (b'.map ψ) * x' :=
    (mul_div_cancel₀ _ hbt).symm
  have hMuMapDegLe : (μ'.map ψ).natDegree ≤ μ.natDegree :=
    natDegree_map_le.trans (by rw [← hμ', natDegree_map_eq_of_injective hLocalizationLift])
  rw [eval_integralTransform _ _ _ hMuMapDegLe hx'] at hEvalEq
  have hMuVanish : aeval x' (μ'.map ψ) = 0 := by
    rcases mul_eq_zero.mp hEvalEq with h | h
    · exact absurd h (aeval_ne_zero_of_transcendental9 hM'.transcendental hEMapUnit)
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h (pow_ne_zero _ hbt)
      · exact h
  obtain ⟨c, hc⟩ := hGenK.2 x' ⟨μ'.map ψ, hMuMapUnit, hMuVanish⟩
  have hShiftVanish : P'.map (mapRingHom ψ) - C (C c * b'.map ψ) = 0 := by
    apply eq_zero_of_natDegree_lt hM'
    · calc (P'.map (mapRingHom ψ) - C (C c * b'.map ψ)).natDegree
          ≤ max (P'.map (mapRingHom ψ)).natDegree (C (C c * b'.map ψ)).natDegree := natDegree_sub_le _ _
        _ = (P'.map (mapRingHom ψ)).natDegree := by rw [natDegree_C, max_eq_left (Nat.zero_le _)]
        _ ≤ P'.natDegree := natDegree_map_le
        _ = P.natDegree := by rw [← hP', natDegree_map_eq_of_injective (Polynomial.map_injective _ hLocalizationLift)]
        _ < d := hPdeg
        _ ≤ G.natDegree := le_natDegree_of_ne_zero hLeadCoeffNe
    · rw [eval₂_sub, eval₂_C, hx', ← hc]
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, aeval_C]
      ring
  apply (hCoeffUnit2.map ψ).ne_zero
  rw [← coefficient_minor_map, sub_eq_zero.mp hShiftVanish, coefficient_minor_constant_mul]

end ArithmeticCore.HankelDeterminantsAndCurves
