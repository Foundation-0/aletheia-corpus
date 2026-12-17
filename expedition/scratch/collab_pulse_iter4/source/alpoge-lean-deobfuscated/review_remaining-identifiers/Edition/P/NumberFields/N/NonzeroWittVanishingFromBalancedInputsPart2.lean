/- Reading edition
Shows that ring maps preserve the augmented coordinates and polynomial constraints, then
combines rescaling estimates with balanced Witt vanishing to obtain nonzero Witt
vanishing.
-/

import P.NumberFields.R.ReductionFromIdealAndHeightEstimatesPart2
import P.NumberFields.E.ExplicitAbcParametersAndBoundsPart2

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.NumberFields.ExplicitAbc
open AuxiliaryTheory MvPolynomial NumberField HeightElimination Module PositivelyHomogeneous.FactorExtension

private theorem map_augmented_coordinates {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι : Type} {s : ℕ} (z : ι → R)
    (U V : Fin s → R) : (fun l => σ (extendedPoint4 z U V l)) = extendedPoint4 (fun l => σ (z l)) (fun j => σ (U j)) fun j => σ (V j) := by
  funext l
  rcases l with l | j | j <;> rfl

private theorem map_augmented_constraints {R S : Type} [CommRing R] [CommRing S] (σ : R →+* S) {ι κ : Type} {s : ℕ}
    (ρ : κ → MvPolynomial ι R) (u : ℕ → ι) (m : Fin s → R) :
    (fun i => MvPolynomial.map σ (extendedRelations4 ρ u m i)) = extendedRelations4 (fun i => MvPolynomial.map σ (ρ i)) u fun j => σ (m j) := by
  funext i
  rcases i with i | j
  · simp [extendedRelations4, map_rename]
  · simp [extendedRelations4]

private theorem is_unit_factor_of_is_unit_prod {S : Type} [CommRing S] {s : ℕ} (f : Fin s → S) (h : IsUnit (∏ j, f j))
    (j : Fin s) : IsUnit (f j) := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ j)] at h
  exact isUnit_of_mul_isUnit_left h

variable {e₀ : ℕ} (he : 1 ≤ e₀)
include he

open PositivelyHomogeneous.FactorExtension.MainReduction5 in
theorem rescaled_projective_threshold_bounds :
  ∀ (F : Type) [Field F] [NumberField F] (B : ℕ → ℕ) (k : ℕ) (J : ℝ), 1 ≤ k →
    fieldErrorTerm e₀ (rescaledRuleBound B k) F ≤ J →
    2 ≤ balanceConstant F ∧ 0 < J ∧ fieldErrorTerm e₀ (B (extendedDegreeBound2 k)) F ≤ 2 * J ∧
    (B (extendedDegreeBound2 k) : ℝ) * Real.log (9 * balanceConstant F ^ 2) ≤ 2 * J ∧
    k * Real.log (9 * balanceConstant F ^ 2) ≤ J ∧ Real.log (9 * balanceConstant F) ≤ J / 4 := by
  intro F _ _ B k J hk hIndexJ
  obtain ⟨hb, hmono, -, hBoundProp, -⟩ := imported_projective_level_bound_properties e₀ F
  have hd : (1 : ℝ) ≤ finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have ha : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg hd
  have hOneLeK : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hβ : (0 : ℝ) ≤ B (extendedDegreeBound2 k) := Nat.cast_nonneg _
  have hq : (rescaledRuleBound B k : ℝ) = 100 * (k : ℝ) ^ 2 * (B (extendedDegreeBound2 k) + 1) := by
    simp only [rescaledRuleBound, extendedDegreeBound2]
    push_cast
    ring
  have hScaledBAddOneLeQ : 100 * ((B (extendedDegreeBound2 k) : ℝ) + 1) ≤ rescaledRuleBound B k := by
    rw [hq]
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ (B (extendedDegreeBound2 k) : ℝ) + 1) (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2 - 1)]
  have hScaledKLeQ : 100 * (k : ℝ) ≤ rescaledRuleBound B k := by
    rw [hq]
    nlinarith [mul_nonneg (by nlinarith : (0 : ℝ) ≤ (k : ℝ) ^ 2) hβ]
  have hRuleBound := hBoundProp (rescaledRuleBound B k) 1 he
  rw [pow_one] at hRuleBound
  have hab : 0 ≤ Real.log (finrank ℚ F) * logRootDiscriminant F := mul_nonneg ha hb
  have hP1 : 1 + Real.log (finrank ℚ F) + logRootDiscriminant F ≤ (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by
    nlinarith
  have hQMulFieldTermLeJ : (rescaledRuleBound B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) ≤ J := by
    linarith
  have hScaledFieldTermLe : 100 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) ≤
      (rescaledRuleBound B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) :=
    mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hJNonneg : 0 < J := by linarith
  have hμ := balance_constant_pos F
  have hFieldBound := log_balance_constant_eq F
  have hLogTwoLeOne : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have hLogNineLeEight : Real.log 9 ≤ 8 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 9)
    linarith
  have hL : Real.log (9 * balanceConstant F ^ 2) ≤ 10 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    nlinarith
  have hLogProductBound : Real.log (9 * balanceConstant F) ≤ 9 * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) := by
    rw [Real.log_mul (by norm_num) hμ.ne']
    nlinarith
  refine ⟨?_, hJNonneg, ?_, ?_, ?_, by linarith⟩
  · have h1 : (1 : ℝ) ≤ (finrank ℚ F : ℝ) ^ 2 := one_le_pow₀ hd
    have h2 : (1 : ℝ) ≤ Real.exp (logRootDiscriminant F) := Real.one_le_exp hb
    unfold balanceConstant
    nlinarith
  · have hle : B (extendedDegreeBound2 k) ≤ rescaledRuleBound B k := by
      have : (B (extendedDegreeBound2 k) : ℝ) ≤ rescaledRuleBound B k := by linarith
      exact_mod_cast this
    have := hmono _ _ hle
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL hβ
    have h2 : 10 * (B (extendedDegreeBound2 k) : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) ≤
        (rescaledRuleBound B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hL (by linarith : (0 : ℝ) ≤ k)
    have h2 : 10 * (k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) ≤
        (rescaledRuleBound B k : ℝ) * (1 + Real.log (finrank ℚ F) + logRootDiscriminant F) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    linarith

theorem nonzero_vanishing_of_balanced (hE : fractionalIdealPlaceBounds) {n a : ℕ} {B : ℕ → ℕ} (hn : 0 < n) (hna : n ≤ a)
    (hB : projectiveBoundHolds (fun F _ _ ι κ _ _ => balancedWittVanishing F ι κ) e₀ n (3 * a) B) :
    projectiveBoundHolds (fun F _ _ ι κ _ _ => nonzeroWittVanishing F ι κ) e₀ n a (rescaledRuleBound B) := by
  intro F _ _ ι κ _ _ s k J hι hκ hsa hak hIndexJ
  have hnk := hna.trans hak
  have hs := hsa.trans hak
  intro z ρ u g τ γ M hz hρ hu hM hSpec
  have hk : 1 ≤ k := hn.trans_le hnk
  obtain ⟨-, hJNonneg, hPhiBound, hB', hKLe, hDerived⟩ := rescaled_projective_threshold_bounds he F B k J hk hIndexJ
  have hFactorization : ∀ j : Fin s, ∃ U V m : 𝓞 F, m * z (u j) = U * V ∧ m ≠ 0 ∧
      (∀ φ : F →+* ℂ, house (U : F) ≤ 3 * ‖φ U‖) ∧ logNorm2 (z (u j)) ≤ logNorm2 U ∧
      logHouse U ≤ logHouse (z (u j)) + Real.log (9 * balanceConstant F) ∧ logHouse V ≤ logHouse (z (u j)) + Real.log (9 * balanceConstant F) ∧
      logHouse m ≤ Real.log (9 * balanceConstant F ^ 2) ∧ logNorm2 m ≤ Real.log (9 * balanceConstant F ^ 2) :=
    fun j => bounded_factorization_of_balancing (balanced_multiple_of_ideal_approx hE) balanced_element_bounds F (z (u j)) (hu j j.2).2.1
  choose U V m hProps6 using hFactorization
  have hKLeDegBound : k ≤ extendedDegreeBound2 k := by unfold extendedDegreeBound2; nlinarith
  have hThreeKLe : 3 * k ≤ extendedDegreeBound2 k := by unfold extendedDegreeBound2; nlinarith
  have hVarCard : Fintype.card (ExtendedVariable ι s) ≤ 3 * a := by
    simp only [ExtendedVariable, Fintype.card_sum, Fintype.card_fin]
    omega
  have hRelCard : Fintype.card (ExtendedRelation κ s) ≤ 3 * a := by
    simp only [ExtendedRelation, Fintype.card_sum, Fintype.card_fin]
    omega
  have hQ : B (extendedDegreeBound2 k) ≤ rescaledRuleBound B k := by
    unfold rescaledRuleBound extendedDegreeBound2
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by norm_num) (pow_pos hk 2)))
  have hTransfer := extended_point_height_bounds F ι s J z u τ U V hJNonneg hDerived hz fun j => ⟨(hProps6 j).2.2.2.2.1, (hProps6 j).2.2.2.2.2.1⟩
  have hReduction := extended_relation_bounds F ι κ s k (rescaledRuleBound B k) (B (extendedDegreeBound2 k)) J z ρ u U V m hk hQ hJNonneg hρ fun j =>
    ⟨(hProps6 j).1, (mul_le_mul_of_nonneg_left (hProps6 j).2.2.2.2.2.2.1 (Nat.cast_nonneg _)).trans hB'⟩
  obtain ⟨hst, hM', hBoundSpec⟩ := extended_stage_and_norm_bounds F ι s k J z u g γ M U V m hk hs hJNonneg hKLe
    (fun j hj => ⟨(hu j hj).1, (hu j hj).2.2.1, (hu j hj).2.2.2⟩) hM hSpec
    fun j => ⟨(hProps6 j).2.1, (hProps6 j).2.2.1, (hProps6 j).2.2.2.1, (hProps6 j).2.2.2.2.2.2.2⟩
  obtain ⟨p, hp, σ, hunit, hkp, hSigmaSpec⟩ := hB F (ExtendedVariable ι s) (ExtendedRelation κ s) s (extendedDegreeBound2 k) (2 * J) hVarCard hRelCard
    (by omega) (by omega) hPhiBound (extendedPoint4 z U V) (extendedRelations4 ρ u m) (extendedStageVariable u s) g (extendedWeight2 τ)
    (fun j => γ j / 2) (M * ∏ j, m j) hTransfer hReduction hst hM' hBoundSpec
  rw [map_mul] at hunit
  refine ⟨p, hp, σ, isUnit_of_mul_isUnit_left hunit, lt_of_le_of_lt hKLeDegBound hkp, ?_⟩
  rw [map_augmented_coordinates, map_augmented_constraints] at hSigmaSpec
  refine descend_factor_extension_vanishing null_space_map_of_stage_bounds reindex_weight_bounds (reindex_relation_space_le reindex_weight_bounds ev_reindex_witt_coordinates) transfer_frobenius_power_mod_relation ev_reindex_witt_coordinates reindex_frobenius_lift_X
    eval_witt_variables_rename p ι κ n s k (extendedDegreeBound2 k) (fun l => σ (z l)) (fun i => MvPolynomial.map σ (ρ i)) u g τ γ (fun j => σ (U j))
    (fun j => σ (V j)) (fun j => σ (m j)) hn hThreeKLe ?_ (fun j hj => (hu j hj).1) hSigmaSpec
  have hProdUnit : IsUnit (∏ j, σ (m j)) := by
    rw [← map_prod]
    exact isUnit_of_mul_isUnit_right hunit
  exact is_unit_factor_of_is_unit_prod _ hProdUnit

end ArithmeticCore.NumberFields.ExplicitAbc
