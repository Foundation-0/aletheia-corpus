/- Reading edition
Proves a uniform bound on degrees of ratios in a vanishing sum of homogeneous binary form
evaluations, linear in the number of zeros, when the remaining terms are linearly
independent.
-/

import P.AdditionalResults.D.DegreeAndHeightOnRationalFunctions
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace SupplementaryConditions.TraceForms.U
open MvPolynomial Matrix
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
open ArithmeticBackground (Qbar ArithmeticCompatibleForms CoordDual)
open SupplementaryConditions.ThetaHeights (Support2 IsRelAlgClosed2 SpecializationProperty)
open scoped Classical
open ArithmeticBackground (indexWeight IndexSet)
theorem star {e : ℕ} (ψ : SupplementaryConditions.HomogeneousSelfMap Qbar 1 e) (e0 : 0 < e) : ∃ φ : Φ →ₐ[Qbar] Φ, (∀ u, indexWeight Qbar (φ u) = e * indexWeight Qbar u) ∧
    ∃ c ≠ 0, ∀ (G : ArithmeticCompatibleForms Qbar 1) d, G.IsHomogeneous d → φ (aeval basePoint G) = c ^ d * aeval basePoint (bind₁ ψ.F G) := by
  have h := height_eval_homogeneous_eq ψ.hom (toD ψ e0).hSolutions
  have n : aeval basePoint (ψ.F 1) ≠ 0 := fun z => ψ.bind_ne_zero_of_pos_degree e0 (X_ne_zero 1) ((bind₁_X_right _ _).trans (eq_zero_of_aeval_basePoint (ψ.hom 1) z))
  obtain ⟨s, hs⟩ : ∃ s, ((aeval basePoint (ψ.F 1))⁻¹ • fun i => aeval basePoint (ψ.F i)) = ![s, 1] :=
    ⟨_, funext fun i => by fin_cases i; exacts [rfl, inv_mul_cancel₀ n]⟩
  rw [← ArithmeticBackground.height_smul _ (inv_ne_zero n), hs] at h
  have t : Transcendental Qbar s := ArithmeticBackground.transcendental_iff_ne_algebra_map.2 fun c z => by
    rw [z, ht_vec_one_eq_indexWeight, degree_algebraMap_eq_zero] at h
    exact (mul_pos (Nat.cast_pos.2 e0) height_basePoint_pos).ne h
  obtain ⟨φ, hφ⟩ : ∃ φ : Φ →ₐ[Qbar] Φ, φ RatFunc.X = s := ⟨IsFractionRing.liftAlgHom (g := Polynomial.aeval s)
    (transcendental_iff_injective.1 t), by rw [← RatFunc.algebraMap_X]; simp [-RatFunc.algebraMap_X]⟩
  have k : ∀ u, (fun i => φ (![u, 1] i)) = ![φ u, 1] := fun u => funext fun i => by fin_cases i <;> simp
  have hPhiVals : (fun i => φ (basePoint i)) = ![s, 1] := hφ ▸ k _
  have r := mul_right_cancel₀ height_basePoint_pos.ne' ((ArithmeticBackground.ht_map_eq_growth_rate_mul φ basePoint).symm.trans (hPhiVals ▸ h))
  refine ⟨φ, fun u => ?_, _, inv_ne_zero n, fun G d g => ?_⟩
  · have := ArithmeticBackground.ht_map_eq_growth_rate_mul φ ![u, 1]
    rw [k, ht_vec_one_eq_indexWeight, ht_vec_one_eq_indexWeight, r] at this
    exact_mod_cast this
  · rw [ArithmeticBackground.algHom_aeval, hPhiVals, ← hs, ArithmeticBackground.aeval_smul_of_is_homogeneous g, aeval_bind₁]
theorem degree_ratio_bound_of_vanishing_sum (r : ℕ) (hr : 0 < r) : ∃ K : ℕ, ∀ (G : Fin (r + 1) → ArithmeticCompatibleForms Qbar 1) (D : ℕ) (T : Finset hMulBound6),
    (∀ i, (G i).IsHomogeneous D) → ∑ i, aeval basePoint (G i) = 0 → LinearIndependent Qbar (fun i : Fin r => aeval basePoint (G i.succ)) →
    (∀ i (a : hMulBound6), eval a.rep (G i) = 0 → a ∈ T) → ∀ i, indexWeight Qbar (aeval basePoint (G i) / aeval basePoint (G 0)) ≤ K * (T.card + 1) := by
  refine ⟨r.choose 2 * ((ArithmeticBackground.ht Qbar basePoint).natAbs + (ArithmeticBackground.ratIndicator Qbar Φ).natAbs), fun G D T h s l z i => ?_⟩
  have hL := IsHomogeneous.prod T (fun a => ratio_scalar_descends a.rep) (fun _ => 1) fun a _ => line_isHomogeneous _
  rw [← Finset.card_eq_sum_ones] at hL
  have hProdNe := mt (eq_zero_of_aeval_basePoint hL) (Finset.prod_ne_zero_iff.2 fun a _ z => linearForm_not_singular (u := 0) a.rep_nonzero (by simp [z, IsSingularPoint]))
  have c := ArithmeticBackground.card_vanishing_places_le hL hProdNe (ArithmeticBackground.finite_vanishing_places hL hProdNe).toFinset fun v hWitness => (ArithmeticBackground.finite_vanishing_places hL hProdNe).mem_toFinset.1 hWitness
  have := (ArithmeticBackground.degree_ratio_le_height (k := Qbar) _ i 0).trans (ArithmeticBackground.height_le_of_linear_relation (fun i => aeval basePoint (G i)) 1 hr
    (fun _ => one_ne_zero) (by simpa using s) l (ArithmeticBackground.finite_vanishing_places hL hProdNe).toFinset fun v hWitness => by
      obtain ⟨x, hx⟩ := v.exists_lift_of_ne_zero basePoint_ne_zero2
      obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep Qbar x hx.1
      have k : ∀ i, v.ord2 (aeval basePoint (G i)) = D * v.placeOrder3 basePoint := fun i => by
        have a : ¬ v.OrderGE (aeval basePoint (G i)) (D * v.placeOrder3 basePoint + 1) := fun a => hWitness ((ArithmeticBackground.finite_vanishing_places hL hProdNe).mem_toFinset.2
          ((hx.vanishes_iff_zero_or_le_order hL).2 ((map_prod _ _ _).trans (Finset.prod_eq_zero (z i (.mk Qbar x hx.1) (by
            rw [← hu, Units.smul_def, eval_smul_of_isHomogeneous2 (h i), (hx.vanishes_iff_zero_or_le_order (h i)).1 ((IndexSet.vanishes_iff_zero_or_le_order (h i)).2 a), mul_zero]))
            ((eval_line_eq_zero_iff (Projectivization.rep_nonzero _) hx.1).2 (Projectivization.mk_rep _).symm)))))
        have b := (IndexSet.vanishes_iff_zero_or_le_order (h i)).1 (v.vanishesToOrder_zero basePoint _)
        rw [IndexSet.ordGe_iff, not_or] at a
        have := (v.ordGe_iff_le_ord a.1).1 b
        omega
      exact fun i j => (k i).trans (k j).symm)
  zify
  refine this.trans ((mul_le_mul_of_nonneg_left ?_ (by positivity)).trans_eq (mul_assoc _ _ _).symm)
  nlinarith [abs_of_pos height_basePoint_pos, neg_abs_le (ArithmeticBackground.ratIndicator Qbar Φ), abs_nonneg (ArithmeticBackground.ratIndicator Qbar Φ), height_basePoint_pos, Nat.cast_nonneg (α := ℤ) T.card]

end SupplementaryConditions.TraceForms.U
