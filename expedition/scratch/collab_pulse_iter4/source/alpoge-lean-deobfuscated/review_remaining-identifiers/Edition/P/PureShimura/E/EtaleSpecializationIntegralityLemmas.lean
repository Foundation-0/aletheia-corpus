/- Reading edition
Collects integrality lemmas for spanned products and admissible setups, covering
congruence, rescaling, chart restriction, coordinate algebraicity, nonvanishing under
algebraic independence, and transport along field automorphisms fixing algebraic numbers.
-/

import P.PureShimura.P.PolynomialSizeAndShiftLemmas

set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.H.IntegralityAndLevelBounds
open MvPolynomial W V K Matrix
open BoundedIntegralClosure (AlgebraicIntegers boundedIntegral_iff_integral_coeffs bounded_integrality_closure)
open Siegel2.F (AlgNumbers)
variable {A κ : Type} [Fintype κ] {Y : Set A} {B B' : ℝ} {k e Q w : ℕ} {a : A → ℂ} {b : A → κ → ℂ} {d t : ℂ} {x : Fin e → ℂ}
  {q : Fin e → MvPolynomial (Fin e) AlgebraicIntegers}
theorem span_products_congr_on_set (h : IntegralBoundedRelation Y B k a b) {a' : A → ℂ} (l : ∀ y ∈ Y, a' y = a y) : IntegralBoundedRelation Y B k a' b :=
  h.imp fun _ u => ⟨u.1, u.2.1, fun y m => l y m ▸ u.2.2.1 y m, u.2.2.2⟩
theorem spanProductsNonzero_int_combo (c : κ → ℤ) (h : ∀ i, |(c i : ℝ)| ≤ Real.exp B) : IntegralBoundedRelation Y (Fintype.card κ + B) 1 (fun y => ∑ i, c i * b y i) b :=
  (boundedIntegral_iff_integral_coeffs _ _ _ _ _).2 ⟨Polynomial.X - Polynomial.C (∑ i, (c i : MvPolynomial κ AlgebraicIntegers) * X i), Polynomial.monic_X_sub_C _, fun y _ => by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_zero, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_intCast, eval₂Hom_X'], fun σ v t u => by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, sub_eq_zero] at u
    rw [u, map_sum, Real.exp_add, pow_one, mul_assoc]
    refine (norm_sum_le_of_le _ (n := fun _ => Real.exp B * ‖v‖) fun i _ => ?_).trans ?_
    · rw [map_mul, map_intCast, eval₂Hom_X', norm_mul, Complex.norm_intCast]
      exact mul_le_mul (h i) (norm_le_pi_norm v i) (norm_nonneg _) (Real.exp_nonneg _)
    · rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) (by positivity)⟩
theorem int_of_scaled_span_products (h : IntegralBoundedRelation Y B k (fun y => d * a y) b) (d0 : d ≠ 0) : Int Y Set.univ k a b := by
  obtain ⟨P, p1, p2, hStep16, -⟩ := h
  refine ⟨P.scaleRoots (C d⁻¹), (Polynomial.monic_scaleRoots_iff _).2 p1, fun m => ⟨?_, fun _ => trivial⟩, fun y m => ?_⟩
  · rw [Polynomial.coeff_scaleRoots, Polynomial.natDegree_scaleRoots, ← C_pow, mul_comm (P.coeff m)]
    exact (p2 m).1.C_mul _
  · simpa [d0] using Polynomial.scaleRoots_eval₂_eq_zero (s := C d⁻¹) (eval (b y)) (hStep16 y m)
theorem inv_smul_eq_cons_one {s : Fin (e + 1) → ℂ} (h : s 0 ≠ 0) : (s 0)⁻¹ • s = Fin.cons 1 (extendProfiles s) :=
  funext fun j => j.cases (inv_mul_cancel₀ h) fun _ => (div_eq_inv_mul _ _).symm
theorem admissible_setup_at_chart {s : A → Fin (e + 1) → ℂ} (h : IntegralBoundedRelation Y B k a s) {y} (m : y ∈ Y) (n : s y 0 ≠ 0) : IntegralRootBound B k (a y / s y 0 ^ k) (extendProfiles (s y)) := by
  obtain ⟨P, p1, p2, hStep16⟩ := (boundedIntegral_iff_integral_coeffs _ _ _ _ _).1 ((bounded_integrality_closure A _ _ Y B B k 1 a s s one_pos h).2.2.2.2 fun y => (s y 0)⁻¹)
  have ev : ∀ (χ : AlgebraicIntegers →+* ℂ) (v : Fin e → ℂ), (eval₂Hom χ v).comp (eval₂Hom C (Fin.cons 1 X : Fin (e + 1) → MvPolynomial (Fin e) AlgebraicIntegers)) =
      eval₂Hom χ (Fin.cons 1 v : Fin (e + 1) → ℂ) := fun χ v => ringHom_ext (by simp) fun j => j.cases (by simp) (by simp)
  refine ⟨_, p1.map (eval₂Hom C (Fin.cons 1 X)), ?_, fun σ v t u => ?_⟩
  · rw [Polynomial.eval₂_map, ev, ← inv_smul_eq_cons_one n, div_eq_inv_mul, ← inv_pow]
    exact p2 y m
  · rw [Polynomial.eval₂_map, ev] at u
    refine (hStep16 σ _ t u).trans ?_
    gcongr
    exact (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => j.cases (by simp) fun j =>
      (norm_le_pi_norm v j).trans (le_add_of_nonneg_left zero_le_one)
theorem isIntegral_of_admissible_setup (h : IntegralRootBound B k t x) : IsIntegral (codeBit_closed x) t := by
  obtain ⟨P, p1, p2, -⟩ := h
  exact ⟨_, p1.map ((evalAlgebraic x).codRestrict (codeBit_closed x) fun p => eval₂_mem (fun _ _ => le_sup_left (a := AlgNumbers) (algInt_mem_algebraicNumbers _)) fun j =>
    le_sup_right (a := AlgNumbers) (Subfield.subset_closure ⟨j, rfl⟩)), (Polynomial.eval₂_map _ _ _).trans p2⟩
theorem coord_algebraic_and_admissible (j : Fin e) : firstRadius 1 x (x j) ∧ IntegralRootBound 0 1 (x j) x :=
  have ev : ∀ (χ : AlgebraicIntegers →+* ℂ) v t, Polynomial.eval₂ (eval₂Hom χ v) t (Polynomial.X - Polynomial.C (X j)) = t - v j := fun χ v t => by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C, eval₂Hom_X']
  ⟨isAlgebraicOverCoords_of_poly (P := Polynomial.X - Polynomial.C (X j)) ((Polynomial.monic_X_sub_C (X j)).map (evalAlgebraic x)).ne_zero
    (Polynomial.natDegree_X_sub_C_le (X j)) (fun m => by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X, Polynomial.coeff_C]
    exact (totalDegree_sub _ _).trans (max_le (by split_ifs <;> simp) (by split_ifs <;> simp)))
    ((Polynomial.eval_map _ _).trans ((ev _ _ _).trans (sub_self _))),
  Polynomial.X - Polynomial.C (X j), Polynomial.monic_X_sub_C _, (ev _ _ _).trans (sub_self _), fun σ v t u => by
    obtain rfl := sub_eq_zero.1 ((ev _ _ _).symm.trans u)
    simpa using (norm_le_pi_norm v j).trans (le_add_of_nonneg_left zero_le_one)⟩
def queryKey : AlgebraicIntegers →+* AlgNumbers := AlgebraicIntegers.subtype.codRestrict AlgNumbers algInt_mem_algebraicNumbers
theorem aeval_map_eq_evalAlgebraic (p : MvPolynomial (Fin e) AlgebraicIntegers) : aeval x (map queryKey p) = evalAlgebraic x p := eval₂_map _ _ _ p
theorem eval_int_poly_ne_zero_of_indep (h : AlgebraicIndependent AlgNumbers x) {p : MvPolynomial (Fin e) AlgebraicIntegers} (n : p ≠ 0) : evalAlgebraic x p ≠ 0 := fun z =>
  n (map_injective queryKey (fun _ _ u => Subtype.ext (congrArg (fun c : AlgNumbers => c.1) u))
    ((algebraicIndependent_iff.1 h _ ((aeval_map_eq_evalAlgebraic p).trans z)).trans (map_zero _).symm))
theorem heightBoundedAtRoots_mul (h : HeightBoundedAtRoots q x B w t) (u : IsBoundedAlgebraic B' d) : HeightBoundedAtRoots q x (B' + B) w (d * t) := by
  refine ⟨fun O => (h.1 O).imp fun f v => ⟨v.1, ?_⟩, fun φ => (h.2 φ).imp fun f v => ⟨v.1, ?_⟩⟩ <;> rw [mul_assoc]
  · obtain ⟨c, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := O) u.1.tower_top
    exact mul_mem c.2 v.2
  · rw [map_mul, norm_mul, Real.exp_add]
    exact mul_le_mul (u.2 φ) v.2 (norm_nonneg _) (Real.exp_nonneg _)
theorem heightBoundedAtRoots_mono (h : HeightBoundedAtRoots q x B w t) (l : B ≤ B') : HeightBoundedAtRoots q x B' w t :=
  ⟨h.1, fun φ => (h.2 φ).imp fun _ v => ⟨v.1, v.2.trans (Real.exp_le_exp.2 l)⟩⟩
theorem box_input_map_of_fixes_algebraics (h : HeightBoundedAtRoots q x B w t) (φ : ℂ ≃+* ℂ) (u : ∀ c ∈ AlgNumbers, φ c = c) : HeightBoundedAtRoots q (φ ∘ x) B w (φ t) := by
  have r : ∀ f, IsRootTuple q x f → IsRootTuple q (φ ∘ x) (φ ∘ f) := fun f v j => Eq.trans (eval₂Hom_congr
    (f₂ := φ.toRingHom.comp AlgebraicIntegers.subtype) (RingHom.ext fun c => (u _ (algInt_mem_algebraicNumbers c)).symm)
    (funext fun i => by by_cases y : i = j <;> simp [y]) rfl) ((map_eval₂Hom _ _ φ.toRingHom (q j)).symm.trans
      ((congrArg φ (v j)).trans (map_zero φ)))
  have k : ∀ f : Fin e → ℂ, φ t * (∏ j, (φ ∘ f) j) ^ w = φ (t * (∏ j, f j) ^ w) := fun f => by simp
  exact ⟨fun O => (h.1 (O.comap φ.toRingHom)).elim fun f v => ⟨_, r f v.1, k f ▸ v.2⟩,
    fun ψ => (h.2 (φ.trans ψ)).elim fun f v => ⟨_, r f v.1, k f ▸ v.2⟩⟩
theorem exists_algebraic_lift {p : MvPolynomial (Fin e) ℂ} (h : p.totalDegree ≤ Q) (u : ∀ μ, IsBoundedAlgebraic B (p.coeff μ)) :
    ∃ q, map AlgebraicIntegers.subtype q = p ∧ q.support = p.support ∧ SizeAtMost2 (e * Q + B) Q q := by
  obtain ⟨q, rfl⟩ := liftData7.lift AlgebraicIntegers p fun μ => (u μ).1
  have s := support_map_of_injective q AlgebraicIntegers.subtype_injective
  replace h : q.totalDegree ≤ Q := by rwa [totalDegree, s] at h
  refine ⟨q, rfl, s.symm, h, fun σ v => ?_⟩
  have o : 1 ≤ 1 + ‖v‖ := le_add_of_nonneg_right (norm_nonneg v)
  rw [coe_eval₂Hom, eval₂_eq, Real.exp_add, mul_assoc]
  refine (norm_sum_le_of_le _ (n := fun _ => Real.exp B * (1 + ‖v‖) ^ Q) fun μ m => ?_).trans ?_
  · rw [norm_mul, norm_prod]
    refine mul_le_mul (by simpa [coeff_map] using (u μ).2 σ) (le_trans ?_ (pow_le_pow_right₀ o ((le_totalDegree m).trans h)))
      (by positivity) (Real.exp_nonneg _)
    rw [Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    simp only [norm_pow]
    gcongr with i
    exact (norm_le_pi_norm v i).trans (le_add_of_nonneg_left zero_le_one)
  · have := Finset.card_le_card_of_injOn (s := q.support) (t := Fintype.piFinset fun _ : Fin e => Finset.range (Q + 1)) (fun μ => μ)
      (fun μ m => Finset.mem_coe.2 (Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le
        ((monomial_le_degreeOf i m).trans ((degreeOf_le_totalDegree q i).trans h))))) DFunLike.coe_injective.injOn
    rw [Fintype.card_piFinset_const, Finset.card_range] at this
    rw [Finset.sum_const, nsmul_eq_mul, Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_right (le_trans (by exact_mod_cast this) (pow_le_pow_left₀ (by positivity)
      (Real.add_one_le_exp (Q : ℝ)) e)) (by positivity)
theorem exists_algebraic_coeff_shift {p : Fin e → MvPolynomial (Fin e) ℂ} (h : ∀ j, p j ≠ 0 ∧ (p j).totalDegree ≤ Q ∧ (∀ i, j < i → (p j).degreeOf i = 0) ∧
    ∀ μ, IsBoundedAlgebraic B ((p j).coeff μ)) : ∃ q : Fin e → MvPolynomial (Fin e) AlgebraicIntegers, ∀ j, q j ≠ 0 ∧ SizeAtMost2 (e * Q + B) (Q + 2) (q j) ∧
      (∀ i, j < i → (q j).degreeOf i = 0) ∧ ∀ v, evalAlgebraic v (q j) = eval v (p j) * (v j * (v j - 1)) := by
  choose q hQLe19 complement_mul_add hDeltaLe4 using fun j => exists_algebraic_lift (h j).2.1 (h j).2.2.2
  refine ⟨fun j => q j * (X j * (X j + C (-1))), fun j => ⟨mul_ne_zero (fun z => (h j).1 (by rw [← hQLe19, z, map_zero]))
    (mul_ne_zero (X_ne_zero j) fun z => by simpa using congrArg constantCoeff z), by
      simpa [sub_eq_add_neg] using (hDeltaLe4 j).mul ((sizeAtMost_X_sub_const j 0).mul (sizeAtMost_X_sub_const j 1)), fun i l => ?_, fun v => ?_⟩⟩
  · have a : (X j : MvPolynomial (Fin e) AlgebraicIntegers).degreeOf i = 0 := (degreeOf_X i j).trans (by simp [l.ne'])
    have b := degreeOf_add_le i (X j : MvPolynomial (Fin e) AlgebraicIntegers) (C (-1))
    have c : (q j).degreeOf i = 0 := by rw [degreeOf_eq_sup, complement_mul_add, ← degreeOf_eq_sup, (h j).2.2.1 i l]
    have d := (degreeOf_mul_le i (q j) _).trans (add_le_add le_rfl ((degreeOf_mul_le i (X j) _).trans (add_le_add le_rfl b)))
    rw [a, c, degreeOf_C] at d
    exact Nat.le_zero.1 d
  · rw [← hQLe19, eval_map, map_mul, map_mul, map_add, eval₂Hom_X', eval₂Hom_C, map_neg, map_one, sub_eq_add_neg]
    rfl
theorem exists_dehomogenization3 {P : MvPolynomial (Fin (e + 1)) ℂ} (h : P.IsHomogeneous P.totalDegree) (n : P ≠ 0) (u : ∀ μ, IsBoundedAlgebraic B (P.coeff μ)) :
    ∃ p : MvPolynomial (Fin e) ℂ, p ≠ 0 ∧ p.totalDegree ≤ P.totalDegree ∧ (∀ μ, IsBoundedAlgebraic (P.totalDegree + B) (p.coeff μ)) ∧
      ∀ x, eval x p = eval (Fin.cons 1 x) P := by
  have ev : ∀ x, eval x (∑ i ∈ Finset.range (P.totalDegree + 1), (finSuccEquiv ℂ e P).coeff i) = eval (Fin.cons 1 x) P := fun x => by
    rw [eval_eq_eval_mv_eval', Polynomial.eval_map, Polynomial.eval₂_eq_sum_range' _ (Nat.lt_succ_of_le
      ((natDegree_finSuccEquiv P).trans_le (degreeOf_le_totalDegree P 0))), map_sum]
    simp
  refine ⟨_, fun z => mul_ne_zero (X_ne_zero 0) n (MvPolynomial.funext fun x => ?_), totalDegree_finsetSum_le fun i _ => ?_,
    fun μ => ?_, ev⟩
  · rw [map_mul, eval_X, map_zero, mul_eq_zero, or_iff_not_imp_left]
    exact fun y => (mul_eq_zero.1 ((estimates6.eval_scale_homogeneous (RingHom.id ℂ) h (x 0)⁻¹ x).symm.trans ((congrArg (eval · P) (inv_smul_eq_cons_one y)).trans
      (by rw [← ev, z, map_zero])))).resolve_left (pow_ne_zero _ (inv_ne_zero y))
  · by_cases z : (finSuccEquiv ℂ e P).coeff i = 0
    exacts [by simp [z], (Nat.le_add_right _ _).trans (totalDegree_coeff_finSuccEquiv_add_le P i z)]
  · simp only [coeff_sum, finSuccEquiv_coeff_coeff]
    refine ⟨IsIntegral.sum _ fun i _ => (u _).1, fun σ => ?_⟩
    rw [map_sum, Real.exp_add]
    refine (norm_sum_le_of_le _ fun i _ => (u _).2 σ).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_succ]
    exact mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (Real.exp_nonneg _)
theorem matrixBlock (U : Matrix (Fin e) (Fin e) ℤ) (h : U.det = 1) {c : ℕ} (c1 : 1 ≤ c) (l : ∀ i j, |U i j| ≤ c) :
    ∃ T T' : Matrix (Fin (e + 1)) (Fin (e + 1)) ℤ, T * T' = 1 ∧ T.det = 1 ∧ (∀ i j, |(T i j : ℝ)| ≤ Real.exp c ∧
      |(T' i j : ℝ)| ≤ Real.exp ((e + 1).factorial * c ^ (e + 1))) ∧
      ∀ x : Fin (e + 1) → ℂ, T.map Int.cast *ᵥ x = Fin.cons (x 0) (U.map Int.cast *ᵥ fun j => x j.succ) := by
  let T : Matrix (Fin (e + 1)) (Fin (e + 1)) ℤ := of fun j => Fin.cons ((Fin.cons 1 0 : Fin (e + 1) → ℤ) j)
    ((Fin.cons 0 U : Fin (e + 1) → Fin e → ℤ) j)
  have d : T.det = 1 := (eq_head_mul_det_of_first_row_zero _ _ fun _ => rfl).trans ((one_mul _).trans h)
  have c2 : (1 : ℤ) ≤ c := by exact_mod_cast c1
  have t : ∀ i j, |T i j| ≤ c := fun i j => i.cases (j.cases c2 fun _ => zero_le_one.trans c2) fun i =>
    j.cases (zero_le_one.trans c2) (l i)
  have ex : ∀ x : ℝ, x ≤ Real.exp x := fun x => (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp x)
  refine ⟨T, T.adjugate, by rw [mul_adjugate, d, one_smul], d, fun i j => ⟨le_trans (by exact_mod_cast t i j) (ex _),
    le_trans ?_ (ex _)⟩, fun x => funext fun j => j.cases ?_ fun j => ?_⟩
  · have := det_le (A := T.updateRow j (Pi.single i 1)) (abv := AbsoluteValue.abs) (x := (c : ℤ)) fun a b => by
      rw [updateRow_apply, Pi.single_apply]
      split_ifs
      exacts [c2, zero_le_one.trans c2, t a b]
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at this
    rw [adjugate_apply]
    exact_mod_cast this
  · refine (Fin.sum_univ_succ _).trans ?_
    change ((1 : ℤ) : ℂ) * x 0 + ∑ i : Fin e, ((0 : ℤ) : ℂ) * x i.succ = x 0
    simp
  · refine (Fin.sum_univ_succ _).trans ?_
    change ((0 : ℤ) : ℂ) * x 0 + ∑ i : Fin e, (U j i : ℂ) * x i.succ = ∑ i : Fin e, (U j i : ℂ) * x i.succ
    simp

end PureShimura2.ModelValuationsAndHeights.H.IntegralityAndLevelBounds
