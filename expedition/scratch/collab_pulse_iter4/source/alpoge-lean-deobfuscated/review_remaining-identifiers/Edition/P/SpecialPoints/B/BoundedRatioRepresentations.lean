/- Reading edition
Studies representations of complex numbers as bounded ratios of polynomial values, proving
monotonicity, common denominators, closure under algebraic dependence, and conversion to
integral plane equations.
-/

import P.SpecialPoints.G.GrowthMonotonicityLemmas
import P.SpecialPoints.S.SpecializationGraphsAndRootLifting
import P.SpecialPoints.B.BoundedIntegralityOfAlgebraicCombinations
import P.SpecialPoints.P.PolynomialMapBoundsAndPredicateTransfer
import P.SpecialPoints.H.HouseBoundedAlgebraicIntegers

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.Z.BoundedRatios
open MvPolynomial PureShimura2.Z PureShimuraBounds2.EffectiveResidueSeparation Siegel2.FrobeniusProjectiveFiltration.Height3
open GrowthBounds (E le_E E_comp)
open Siegel2.FrobeniusProjectiveFiltration (HasPermutationExpansion intPolyEval hMulBound6 BinaryPolynomial2 hErrorNonneg2 Indep)
open Siegel2.F (AlgNumbers)
variable {σ ι τ : Type} {T : σ → ℂ} {a z : ℂ} {R Y : ℕ}

def Frame2 (T : σ → ℂ) (a : ℂ) (Y : ℕ) : Prop := ∃ c : ℂ, c ≠ 0 ∧ Condition T c Y ∧ Condition T (c * a) Y
theorem survives (hY : GrowthBounds.ScaleAtLeast65536 Y) {q : Polynomial (MvPolynomial σ ℤ)} (d : q.natDegree ≤ Y) (h : ∀ k, HasPermutationExpansion (q.coeff k) Y (2 ^ Y))
    (e : q.eval₂ (intPolyEval T) a = 0) (n : q.map (intPolyEval T) ≠ 0) : Frame2 T a (E 1 Y) := by
  induction c : q.support.card using Nat.strong_induction_on generalizing q with | _ m ih =>
  by_cases l : intPolyEval T q.leadingCoeff = 0
  · have u : q.eraseLead.map (intPolyEval T) = q.map (intPolyEval T) := Polynomial.ext fun k => by
      rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.eraseLead_coeff]
      split_ifs with o
      exacts [(map_zero _).trans (o ▸ l.symm), rfl]
    refine ih _ (c ▸ Polynomial.eraseLead_support_card_lt fun o => n (by simp [o]))
      (Polynomial.eraseLead_natDegree_le_aux.trans d) (fun k => ?_) (by rw [← Polynomial.eval_map, u, Polynomial.eval_map, e]) (u ▸ n) rfl
    rw [Polynomial.eraseLead_coeff]
    split_ifs
    exacts [zero_polynomial_bound, h k]
  · exact ⟨_, l, (integral_of_bounded_poly hY (h _)).up 1, lead hY d h e⟩
theorem Frame2.mono {Y' : ℕ} (h : Frame2 T a Y) (l : Y ≤ Y') : Frame2 T a Y' := h.imp fun _ h => ⟨h.1, h.2.1.mono l, h.2.2.mono l⟩
theorem bounded_ratio_of_root_data (hY : GrowthBounds.ScaleAtLeast65536 Y) (h : flagWeightsSatisfy Y a) : Frame2 T a (E 1 Y) := by
  obtain ⟨P, P0, d, h, e⟩ := h
  have u : (intPolyEval T).comp C = algebraMap ℤ ℂ := RingHom.ext_int _ _
  refine survives hY (q := P.map C) (Polynomial.natDegree_map_le.trans d) (fun k => ?_) (by rw [Polynomial.eval₂_map, u]; exact e) ?_
  · rw [Polynomial.coeff_map]
    exact polynomial_bound_of_small_coeffs (Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (h k)))
  · rwa [Polynomial.map_map, u, Polynomial.map_ne_zero_iff (algebraMap ℤ ℂ).injective_int]
theorem valuation_operator_le_pow (t : ℂ) (Q : MvPolynomial (Option σ) ℤ) :
    ((optionEquivLeft ℤ σ Q).map (intPolyEval T)).eval t = aeval (fun o : Option σ => o.elim t T) Q := by
  rw [Polynomial.eval_map, (EqualityExpansion.opt _ _ Q).1]
  simp [intPolyEval]
theorem exists_simple_root_expansion (hStep16 : hErrorNonneg2) (n : ℕ) {Q : MvPolynomial (Option σ) ℤ} {B : ℝ} (h : HasPermutationExpansion Q Y B) (b : 0 ≤ B)
    (d : ((optionEquivLeft ℤ σ Q).map (intPolyEval T)).natDegree ≤ n) (u : (optionEquivLeft ℤ σ Q).map (intPolyEval T) ≠ 0)
    (e : aeval (fun o : Option σ => o.elim z T) Q = 0) : ∃ Q : MvPolynomial (Option σ) ℤ, HasPermutationExpansion Q Y (2 ^ (n * Y) * B) ∧
      aeval (fun o : Option σ => o.elim z T) Q = 0 ∧ aeval (fun o : Option σ => o.elim z T) (pderiv none Q) ≠ 0 := by
  induction n generalizing Q B with
  | zero => exact absurd d (Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root u ((valuation_operator_le_pow z Q).trans e))).not_ge
  | succ n ih =>
    have l := Polynomial.natDegree_pos_iff_degree_pos.2 (Polynomial.degree_pos_of_root u ((valuation_operator_le_pow z Q).trans e))
    by_cases o : aeval (fun o : Option σ => o.elim z T) (pderiv none Q) = 0
    · have v : (optionEquivLeft ℤ σ (pderiv none Q)).map (intPolyEval T) = ((optionEquivLeft ℤ σ Q).map (intPolyEval T)).derivative := by
        rw [Polynomial.derivative_map, (EqualityExpansion.opt (intPolyEval T) z Q).2]
      rw [add_one_mul, pow_add, mul_assoc]
      exact ih ((hStep16 _ Q Y B none).1 h) (by positivity) (v ▸ Nat.le_of_lt_succ ((Polynomial.natDegree_derivative_lt l.ne').trans_le d))
        (v ▸ mt Polynomial.natDegree_eq_zero_of_derivative_eq_zero l.ne') o
    · exact ⟨Q, h.mono le_rfl (le_mul_of_one_le_left b (one_le_two_pow_real _)), e, o⟩
variable [Fintype σ] [Fintype ι] [Fintype τ]
theorem den (hY : GrowthBounds.ScaleAtLeast65536 Y) (c : Fintype.card τ ≤ Y) {u : τ → ℂ} (h : ∀ i, Frame2 T (u i) Y) :
    ∃ Δ : ℂ, Δ ≠ 0 ∧ ∀ o : Option τ, Condition T (o.elim Δ fun i => Δ * u i) (E 2 Y) := by
  classical
  choose f hAtZero3 f1 f2 using h
  have p (s : Finset τ) : Condition T (∏ i ∈ s, f i) (E 1 Y) := by
    simpa using (integral_of_bounded_poly (T := f) hY (permutation_expansion_mono (boundedPoly_prod s fun i _ => poly_bound_X i) ((mul_one _).trans_le (s.card_le_univ.trans c)))).translateWitt hY c f1
  refine ⟨∏ i, f i, Finset.prod_ne_zero_iff.2 fun i _ => hAtZero3 i, fun o => ?_⟩
  rcases o with _ | i
  · exact (p _).up 1
  · rw [Option.elim_some, ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), mul_assoc]
    exact (p _).mul (hY.E 1) ((f2 i).up 1)
theorem exists_root_of_pow_eq (g : GrowthBounds.ScaleAtLeast65536 R) (c : Fintype.card ι ≤ R) {x : ι → ℂ} (hx : ∀ i, Frame2 T (x i) (E 2 R)) {P : MvPolynomial (ι ⊕ Unit) ℂ}
    (p : PureShimuraBounds2.productCoeff R P) (e : eval (Sum.elim x fun _ => z) P = 0) {t : ℂ} (n : eval (Sum.elim x fun _ => t) P ≠ 0) : Frame2 T z (E 5 R) := by
  classical
  have s : P.support.card ≤ (R + 1) ^ (R + 1) := (K.AuxiliaryGaloisFields.card_support_le5 p.1).trans (Nat.pow_le_pow_right (by omega) (by simpa))
  have c' : Fintype.card (Option (ι ⊕ P.support)) ≤ E 1 R :=
    le_trans (b := R + (R + 1) ^ (R + 1) + 1) (by simp only [Fintype.card_option, Fintype.card_sum, Fintype.card_coe]; omega) (tower_bound_of_le g)
  obtain ⟨Δ, hDelta, h⟩ := den (T := T) (g.E 2) (((Fintype.card_option.ge.trans' (Nat.le_succ _)).trans c').trans (le_E 1 _))
    (u := Sum.elim x fun m : P.support => P.coeff m) (Sum.forall.2 ⟨hx, fun m => (bounded_ratio_of_root_data g (p.2 m)).mono (le_E 1 _)⟩)
  have d (m : P.support) : ∑ j, m.1 (.inl j) + m.1 (.inr ()) ≤ R := by
    have := (le_totalDegree m.2).trans p.1
    rwa [Finsupp.sum_fintype _ _ fun _ => rfl, Fintype.sum_sum_type, Fintype.sum_unique (ι := Unit)] at this
  let q : Polynomial (MvPolynomial (Option (ι ⊕ P.support)) ℤ) := ∑ m : P.support, Polynomial.monomial (m.1 (.inr ()))
    (X (some (.inr m)) * X none ^ (R - ∑ j, m.1 (.inl j)) * ∏ j, X (some (.inl j)) ^ m.1 (.inl j))
  have v (t : ℂ) : q.eval₂ (intPolyEval fun o => o.elim Δ fun i => Δ * Sum.elim x (fun m : P.support => P.coeff m) i) t =
      Δ ^ (R + 1) * eval (Sum.elim x fun _ => t) P := by
    rw [Polynomial.eval₂_finsetSum, eval_eq', ← Finset.sum_coe_sort P.support, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right _ _).trans (d m))
    rw [Polynomial.eval₂_monomial, Nat.sub_eq_of_eq_add' hr, show Δ ^ (R + 1) = _ from congrArg (fun n => Δ ^ (n + 1)) hr]
    simp only [intPolyEval, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_pow, map_prod, aeval_X, Option.elim_some, Option.elim_none,
      Sum.elim_inl, Sum.elim_inr, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Fintype.prod_sum_type,
      Fintype.sum_unique]
    ring
  obtain ⟨b, exists_injective_family_of_distinct_fibers, b1, b2⟩ := survives (g.E 1) (q := q) (Polynomial.natDegree_sum_le_of_forall_le _ _ fun m _ =>
    (Polynomial.natDegree_monomial_le _).trans (((Nat.le_add_left _ _).trans (d m)).trans (le_E 1 R))) (fun k => by
      rw [Polynomial.finsetSum_coeff]
      refine permutation_expansion_mono (poly_bound_sum_monomials (X := (R + 1) ^ (R + 1)) (Y := 1 + R + R * R) (fun m _ => ?_)
        ((Fintype.card_coe _).trans_le (s.trans Nat.lt_two_pow_self.le))) (tower_bound_of_le g)
      rw [Polynomial.coeff_monomial]
      split_ifs
      · exact boundedPoly_mul (boundedPoly_mul (poly_bound_X _) (permutation_expansion_mono (coeffBound_pow (poly_bound_X _) _) (by omega))) (permutation_expansion_mono (boundedPoly_prod (Y := R) _ fun j _ =>
          permutation_expansion_mono (coeffBound_pow (poly_bound_X _) _) ((mul_one _).trans_le ((Finset.single_le_sum (f := fun j => m.1 (.inl j))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans ((Nat.le_add_right _ _).trans (d m))))) (Nat.mul_le_mul_right _ c))
      · exact zero_polynomial_bound) ((v z).trans (by rw [e, mul_zero])) fun o => mul_ne_zero (pow_ne_zero _ hDelta) n (by
        rw [← v, ← Polynomial.eval_map, o, Polynomial.eval_zero])
  exact ⟨b, exists_injective_family_of_distinct_fibers, (b1.up 2).translateWitt (g.E 4) (c'.trans (le_E 3 _)) h, (b2.up 2).translateWitt (g.E 4) (c'.trans (le_E 3 _)) h⟩
theorem frame_matrix_of_bounded_relation (p1 : hMulBound6) (p2 : BinaryPolynomial2) (g : GrowthBounds.ScaleAtLeast65536 R) {s : ℕ} (c : s ≤ R) {w : Fin s → ℂ} (h : HasBoundedSimpleRootRelation R w z) : Frame2 w z (E 2 R) := by
  obtain ⟨Q, a, b, d⟩ := h
  obtain ⟨a1, a2⟩ := p1 _ Q _ _ a
  refine survives (g.E 1) (q := optionEquivLeft ℤ _ Q) (((natDegree_optionEquivLeft _ _).trans_le (degreeOf_le_totalDegree _ _)).trans
    (a1.trans (le_E 1 R))) (fun k => (p2 _ _ R (2 ^ R) ((totalDegree_coeff_optionEquivLeft_le _ _ Q _).trans a1) fun μ => by
      rw [optionEquivLeft_coeff_coeff]; exact a2 _).mono (le_E 1 R) ?_) (by rw [← Polynomial.eval_map, valuation_operator_le_pow, b]) fun o => d ?_
  · rw [Fintype.card_fin]
    exact_mod_cast (tower_bound_of_le g (a := (R + 1) ^ s * 2 ^ R)).trans Nat.lt_two_pow_self.le
  · rw [← valuation_operator_le_pow, ← (EqualityExpansion.opt (intPolyEval w) z Q).2, ← Polynomial.derivative_map, o, Polynomial.derivative_zero, Polynomial.eval_zero]
theorem bounded_relation_of_frame_matrix (hStep16 : hErrorNonneg2) (g : GrowthBounds.ScaleAtLeast65536 Y) {s : ℕ} {w : Fin s → ℂ} (i : AlgebraicIndependent ℚ w) (h : Frame2 w z Y) : HasBoundedSimpleRootRelation (E 4 Y) w z := by
  obtain ⟨b, exists_injective_family_of_distinct_fibers, b1, b2⟩ := h
  obtain ⟨F, hF, hG, hH⟩ := exists_common_denominator8 g {b} (by have := nine_le_of_large g; simp only [Finset.card_singleton]; omega) (by simpa)
  obtain ⟨p, ⟨m, d, k⟩, e⟩ : Condition w _ (E 3 Y) := (hH b (Finset.mem_singleton_self b)).mul (g.E 2) (b2.up 2)
  rw [← mul_assoc, div_mul_cancel₀ _ exists_injective_family_of_distinct_fibers] at e
  replace hG : HasPermutationExpansion F (E 3 Y) (2 ^ E 3 Y) := permutation_expansion_mono hG (le_E 2 _)
  have g' := g.E 3
  change HasBoundedSimpleRootRelation (E 1 (E 3 Y)) w z
  generalize E 3 Y = Z at d k hG g' ⊢
  have hAtZero3 : intPolyEval w F ≠ 0 := fun o => hF (algebraicIndependent_iff.1 (i.restrictScalars (algebraMap ℤ ℚ).injective_int) F o)
  let Q : MvPolynomial (Option (Fin s)) ℤ := ∑ j ∈ Finset.range (p.natDegree + 1), rename some (p.coeff j) * (rename some F * X none) ^ j
  have v : (optionEquivLeft ℤ _ Q).map (intPolyEval w) = (p.map (intPolyEval w)).comp (Polynomial.C (intPolyEval w F) * Polynomial.X) := Polynomial.funext fun t => by
    rw [valuation_operator_le_pow, Polynomial.eval_comp, Polynomial.eval_map, Polynomial.eval₂_eq_sum_range, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    simp [Q, intPolyEval, aeval_rename, Function.comp_def]
  obtain ⟨Q', h⟩ := exists_simple_root_expansion (T := w) (z := z) hStep16 Z (Q := Q) (poly_bound_sum_monomials (X := Z) (Y := Z + Z * (Z + 1)) (fun j hj => boundedPoly_mul (rename_bound _ (k j))
    (permutation_expansion_mono (coeffBound_pow (boundedPoly_mul (rename_bound _ hG) (poly_bound_X _)) j) (Nat.mul_le_mul_right _ ((Finset.mem_range_succ_iff.1 hj).trans d))))
    ((Finset.card_range _).trans_le (d.trans_lt Nat.lt_two_pow_self))) (by positivity)
    (by rw [v, Polynomial.natDegree_comp, Polynomial.natDegree_C_mul_X _ hAtZero3, mul_one]; exact Polynomial.natDegree_map_le.trans d)
    (by rw [v, Ne, Polynomial.comp_C_mul_X_eq_zero_iff (mem_nonZeroDivisors_of_ne_zero hAtZero3)]; exact (m.map _).ne_zero)
    (by rw [← valuation_operator_le_pow, v, Polynomial.eval_comp, Polynomial.eval_map, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, e])
  exact ⟨Q', h.1.mono (tower_bound_of_le g') ((pow_add _ _ _).ge.trans (twice_last_radius_le_twice_total (tower_bound_of_le g'))), h.2⟩
theorem exists_approx_zero (p1 : hMulBound6) (p2 : BinaryPolynomial2) (hStep16 : hErrorNonneg2) : ForAllFrameReductions fun η I R => ∀ z : ℂ, firstRadius ℂ R η z → HasBoundedSimpleRootRelation (A 3 R) (η ∘ I) z := fun s κ _ η I R g n h z r => by
  obtain ⟨P, p, e, t, u⟩ := r ()
  have v (t : ℂ) : eval (Sum.elim (fun i : κ × Unit => η i.1) fun _ : Unit => t) P = ev (η, t) P :=
    congrArg (eval · P) (funext fun i => by cases i <;> rfl)
  have c : s ≤ R := (Fintype.card_fin s).ge.trans ((Fintype.card_le_of_injective _ h.1.injective.of_comp).trans n)
  exact (bounded_relation_of_frame_matrix hStep16 (GrowthBounds.ScaleAtLeast65536.E g 5) h.1 (exists_root_of_pow_eq g (by simpa) (fun i : κ × Unit => frame_matrix_of_bounded_relation p1 p2 g c (h.2 i.1)) p ((v z).trans e)
    ((v t).trans_ne u))).mono ((E_comp 4 5 R).trans_le (iterate_le_ack_bound 9 R g (tower_bound_of_le g)))
theorem polynomial_bezout_preparation (p1 : hMulBound6) (p2 : BinaryPolynomial2) (hStep16 : hErrorNonneg2) : PolynomialBezoutPreparation := fun s κ _ η I R g n h z r =>
  (exists_approx_zero p1 p2 hStep16 s κ η I R g n h z r).mono (A_mono_left (by omega) R)

omit [Fintype ι] in
theorem lift {P : MvPolynomial ι ℂ} (h : PureShimuraBounds2.productCoeff R P) : ∃ P' : MvPolynomial ι AlgNumbers, ∀ x, aeval x P' = eval x P := by
  obtain ⟨P, rfl⟩ : P ∈ (MvPolynomial.map (algebraMap AlgNumbers ℂ)).range := mem_range_map_iff_coeffs_subset.2 fun c hc => by
    obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
    obtain ⟨p, p0, -, -, e⟩ := h.2 m
    exact ⟨⟨_, mem_algebraicClosure_iff.2 ((IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).1 ⟨p, p0, e⟩)⟩, rfl⟩
  exact ⟨P, fun x => (aeval_map_algebraMap ℂ x P).symm⟩
theorem compatible_forms_add_mul {α : Type} [FiniteCoords ℂ α] (g : ScaleAtLeast65536 R) (n : lexKey ℂ α ≤ R) (k : ℕ) {f f' : α → ℂ} (h : ArithmeticCompatibleForms ℂ (A k R) f) (h' : ArithmeticCompatibleForms ℂ (A k R) f') :
    (ArithmeticCompatibleForms ℂ (A (k + 1) R) fun a => f a + f' a) ∧ ArithmeticCompatibleForms ℂ (A (k + 1) R) fun a => f a * f' a := by
  have l := Z.le_ack_iterate2 k R
  rw [A_succ]
  simpa using (K.P.right_base_of_compatible_forms ℂ α α _ (linear_log_le_sq g l) (n.trans l) (n.trans l)).2.2.2.2.2.1 Bool Finset.univ (cond · f f')
    (K.P.eq_zero_of_zsmul_eq_zero (linear_log_le_sq g l) (k := 2)) fun i _ => by cases i; exacts [h', h]
theorem bounded_equiv_of_indep_specialization (p1 : hMulBound6) (p2 : BinaryPolynomial2) (hStep16 : hErrorNonneg2) (sp : FrameProjectionLifting) : ClassificationStatement := fun s κ _ η I R g n h x hx ind P Q p q => by
  obtain ⟨P', e⟩ := lift p
  obtain ⟨Q', e'⟩ := lift q
  have v (y : κ → ℂ) : aeval y (rename Prod.fst (P' - Q')) = ev y P - ev y Q := by rw [aeval_rename, map_sub, e, e']; rfl
  refine ⟨fun a => by_contra fun b => ?_, fun a => sub_eq_zero.1 ((v x).symm.trans (mem_frameVariety_iff.1 hx _ ((v η).trans (sub_eq_zero.2 a))))⟩
  have l : R < A 1 R := lt_ack_right 6 R
  have g' := linear_log_le_sq g l.le
  have n0 : lexKey ℂ (κ → ℂ) ≤ R := (show Fintype.card (κ × Unit) = _ by simp).trans_le n
  have n1 : lexKey ℂ ((κ → ℂ) × ℂ) ≤ A 1 R := (Fintype.card_sum (α := κ × Unit) (β := Unit)).trans_le (n0.trans_lt l)
  obtain ⟨-, f1, f2, -⟩ := K.P.right_base_of_compatible_forms ℂ (κ → ℂ) ℂ _ g' (n0.trans l.le) (K.P.eq_zero_of_zsmul_eq_zero g' (k := 1))
  have hEvP (P) (p : PureShimuraBounds2.productCoeff R P) : ArithmeticCompatibleForms ℂ (A 1 (A 1 R)) fun a : (κ → ℂ) × ℂ => ev a.1 P :=
    (K.P.right_base_of_compatible_forms ℂ _ _ _ g' n1 (n0.trans l.le)).2.2.2.2.1 ℂ _ (ev · P) f1 fun _ => ⟨P, polynomial_bound_mono2 p l.le, fun _ => rfl⟩
  have hNegOne : ArithmeticCompatibleForms ℂ (A 1 R) fun _ : (κ → ℂ) × ℂ => (-1 : ℂ) := K.P.constantLift fun _ => K.P.height_bound_of_mul_fourth_pow_eq_one (z := (-1 : ℂ)) g' 1 (by omega) (by norm_num)
  obtain ⟨G, hG2, G2⟩ := (compatible_forms_add_mul g' n1 3 (compatible_forms_add_mul g' n1 2 (compatible_forms_add_mul g' n1 1 (K.P.mono f2 (Z.le_ack_iterate2 1 _)) (hEvP P p)).2 (K.P.mono hNegOne (Z.le_ack_iterate2 2 _))).1
    (K.P.mono (compatible_forms_add_mul g' n1 1 (compatible_forms_add_mul g' n1 0 hNegOne f2).2 (hEvP Q q)).2 (A_mono_left (by omega) _))).1 ()
  have hEvG (t : ℂ) : ev (η, t) G = t * (ev η P - ev η Q) - 1 := (G2 _).symm.trans (by
    change t * ev η P + -1 + -1 * t * ev η Q = _
    ring)
  have i := inv_mul_cancel₀ (sub_ne_zero.2 b : ev η P - ev η Q ≠ 0)
  have hAck := Z.le_ack_iterate2 5 R
  have hTrans := l.trans_le (A_mono_left (show 1 ≤ 8 by omega) R)
  obtain ⟨y, hy, rfl⟩ := sp s (Option κ) (·.elim (ev η P - ev η Q)⁻¹ η) (some ∘ I) (A 8 R) (linear_log_le_sq g hTrans.le)
    (Fintype.card_option.trans_le (n.trans_lt hTrans)) ⟨h.1, Option.forall.2 ⟨A_apply_A 3 5 R ▸ exists_approx_zero p1 p2 hStep16 s κ η I _ (linear_log_le_sq g hAck) (n.trans hAck)
      (h.mono hAck) _ fun _ => ⟨G, A_apply_A 4 1 R ▸ hG2, (hEvG _).trans (sub_eq_zero.2 i), 0, (hEvG 0).trans_ne (by simp)⟩,
      fun j => (h.2 j).mono hTrans.le⟩⟩ κ some I rfl x hx (A_succ 8 R ▸ ind)
  have := mem_frameVariety_iff.1 hy (X none * rename some (rename Prod.fst (P' - Q')) - 1) (by
    rw [map_sub, map_mul, aeval_X, aeval_rename, v, map_one]; exact sub_eq_zero.2 i)
  rw [map_sub, map_mul, aeval_rename, v, sub_eq_zero.2 (show ev (y ∘ some) P = ev (y ∘ some) Q from a)] at this
  simp at this

end PureShimuraBounds2.Z.BoundedRatios
