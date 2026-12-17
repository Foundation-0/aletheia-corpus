/- Reading edition
Uses sign invariance of grid steps and their self-energy bound to control stacked squared
norms and the norm of a local expansion.
-/

module
public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.P.PositiveScaleStackEnergyBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BlockApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.DefectVanishesOn

open Classical

variable {w : ZeroEstimates.Setup2}

namespace ApproxLemmas

theorem within_bounds_of_exp_support {η : ℝ} {m : ℕ} {f : ℤ → ℕ} (hη : 0 < η) (hm : ∀ k, f k ≤ m)
    (hs : ∀ k, f k ≠ 0 → 1.33 ≤ Real.exp (k * η) ∧ Real.exp ((k + 1) * η) ≤ 1.47) :
    (WeightSystem.indicatorBelow f).withinBounds m 0 (MatrixExpBound.topScaleIndex η) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k a b hab
    show WeightSystem.indicatorBelow f b k ≤ WeightSystem.indicatorBelow f a k
    unfold WeightSystem.indicatorBelow
    split_ifs <;> first | exact le_rfl | (exfalso; omega) | norm_num
  · intro j k
    unfold WeightSystem.indicatorBelow
    split_ifs <;> simp
  · intro j k hj
    have := hm k
    unfold WeightSystem.indicatorBelow
    rw [if_neg (by omega)]
  · intro j k hNonzero
    have hf : f k ≠ 0 := by
      intro h0
      apply hNonzero
      simp [WeightSystem.indicatorBelow, h0]
    obtain ⟨h1, h2⟩ := hs k hf
    have hk : (0 : ℝ) < k := by
      by_contra hc
      push_neg at hc
      have hKEtaNonpos : (k : ℝ) * η ≤ 0 := by nlinarith
      have := Real.exp_le_one_iff.2 hKEtaNonpos
      linarith
    constructor
    · exact_mod_cast hk.le
    · unfold MatrixExpBound.topScaleIndex
      rw [Int.lt_ceil, lt_div_iff₀ hη]
      have h3 : ((k : ℝ) + 1) * η ≤ Real.log 1.47 := by
        rw [← Real.log_exp (((k : ℝ) + 1) * η)]
        exact Real.log_le_log (Real.exp_pos _) h2
      have h4 : Real.log 1.47 < Real.log 1.8 := Real.log_lt_log (by norm_num) (by norm_num)
      nlinarith

theorem bounded_step_zero_scale {P : WeightSystem} {m : ℕ} {k₁ : ℤ} (hP : P.withinBounds m 0 k₁) (η : ℝ) :
    P.toBoundedStep 0 η = fun _ _ => 0 := by
  funext j μ
  unfold WeightSystem.toBoundedStep
  split_ifs
  · simp only [div_zero, Real.log_zero, zero_div, Int.ceil_zero, zero_sub]
    by_contra hNonzero
    have := (hP.2.2.2 j (-1) hNonzero).1
    omega
  · rfl

theorem bounded_step_eq_neg_scale (P : WeightSystem) (h η : ℝ) : P.toBoundedStep h η = P.toBoundedStep (-h) η := by
  funext j μ
  unfold WeightSystem.toBoundedStep
  split_ifs
  · rw [div_neg, Real.log_neg_eq_log]
  · rfl

theorem bounded_step_self_energy_le {P : WeightSystem} {m n : ℕ} {h η : ℝ} (hη : 0 < η) (hEtaLe : η ≤ 1 / 50)
    (hP : P.withinBounds m 0 (MatrixExpBound.topScaleIndex η)) : crossEnergy n (P.toBoundedStep h η) (P.toBoundedStep h η) ≤ m := by
  have pos : ∀ h' : ℝ, 0 < h' → crossEnergy n (P.toBoundedStep h' η) (P.toBoundedStep h' η) ≤ m := by
    intro h' hh'
    have hmono : crossEnergy n (P.toBoundedStep h' η) (P.toBoundedStep h' η) ≤
        crossEnergy (max n m) (P.toBoundedStep h' η) (P.toBoundedStep h' η) := by
      unfold crossEnergy
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_left n m)) fun j _ _ => ?_
      refine setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
      exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (Set.mem_Ioi.1 hμ).le
    exact hmono.trans (PositiveScaleEnergy.positive_step_self_energy_le hh' hη hEtaLe (le_max_right n m) hP)
  rcases lt_trichotomy h 0 with hn | h0 | hp
  · rw [bounded_step_eq_neg_scale P h η]
    exact pos (-h) (neg_pos.2 hn)
  · subst h0
    rw [bounded_step_zero_scale hP η]
    simp [crossEnergy]
  · exact pos h hp

theorem stack_norm_sq_le_card_mul {sc : InfiniteDepthScaling} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q]
    {a : σ → WeightSystem} {m : ℕ} (hT : 1 ≤ sc.T) (hη : 0 < η) (hEtaLe : η ≤ 1 / 50)
    (ha : ∀ α, (a α).withinBounds m 0 (MatrixExpBound.topScaleIndex η)) (ζ : ∀ α, CellStableFamily w sc q ((a α).toBoundedStep h η))
    (hζ : ∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) (X : SampleDomain → ∀ _ : σ, ZMod q) (hX : Uniform2 X) :
    norm2 ((StructuralData.stack fun α => (ζ α).toStructuralData).Y X) ^ 2 ≤ (m + 1) * Fintype.card σ := by
  have hBc := (nondegenerate_family_iff (E := fun α ω => X ω α)).1 hX
  have hYMem : ∀ α, (ζ α).Y (fun o => X o α) ∈ stabilizerSlice w.A (fun o => X o α) :=
    fun α => ⟨(ζ α).fix _ (hBc.1 α), (ζ α).mean _ (hBc.1 α)⟩
  have P : norm2 ((StructuralData.stack fun α => (ζ α).toStructuralData).Y X) ^ 2 = ∑ α, norm2 ((ζ α).Y fun o => X o α) ^ 2 := by
    rw [← inner_self]
    simp only [← inner_self]
    exact PrimePowerApproximation.IndependentSums.gram_boxSum_of_indep hBc.2 hYMem hYMem
  have hInvTLeOne : 1 / sc.T ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hT
  have hNormYSqLe : ∀ α, norm2 ((ζ α).Y fun o => X o α) ^ 2 ≤ m + 1 := by
    intro α
    have e1 := (abs_le.1 ((hζ α).norm_sq_eq_weighted_step_sum _ (hBc.1 α))).2
    have e2 := bounded_step_self_energy_le (n := sc.n) (h := h) hη hEtaLe (ha α)
    linarith
  rw [P]
  calc ∑ α, norm2 ((ζ α).Y fun o => X o α) ^ 2 ≤ ∑ _α : σ, ((m : ℝ) + 1) :=
        Finset.sum_le_sum fun α _ => hNormYSqLe α
    _ = (m + 1) * Fintype.card σ := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        ring

end ApproxLemmas

theorem profile_expansion_norm_le {sc : InfiniteDepthScaling} {h η : ℝ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀] {g : σ₀ → ℤ → ℕ} {q : ℕ}
    [NeZero q] {D R o ε lo U δ : ℝ} {m : ℕ} (hη : 0 < η) (hEtaLe : η ≤ 1 / 100) (hT : 1 ≤ sc.T)
    (hg : HasBandSupport η m g) (hε : 0 ≤ ε) (S : BandExpansionData w sc h η σ₀ g q D R o ε lo U δ) :
    familyNorm S.st.y ≤ (ε + Real.sqrt (m + 1)) * Real.sqrt (Fintype.card σ₀) := by
  have hEtaLeFiftieth : η ≤ 1 / 50 := by linarith
  have ha : ∀ α, (WeightSystem.indicatorBelow (g α)).withinBounds m 0 (MatrixExpBound.topScaleIndex η) := fun α =>
    ApproxLemmas.within_bounds_of_exp_support hη (fun k => hg.1 α k) (fun k => hg.2 α k)
  have hc : 0 ≤ Real.sqrt (Fintype.card σ₀) := Real.sqrt_nonneg _
  by_cases hX : ∃ X : SampleDomain → Box (fun _ : σ₀ => q), Uniform2 X
  · obtain ⟨X, hX⟩ := hX
    rw [unselectedFactor_eq_normFromZero _ X hX]
    have hn := S.st.controlled_approx_of_same_point X hX
    have hp := ApproxLemmas.stack_norm_sq_le_card_mul hT hη hEtaLeFiftieth ha S.st.ζ S.st.good X hX
    have hp' : norm2 ((StructuralData.stack fun α => (S.st.ζ α).toStructuralData).Y X) ≤
        Real.sqrt (m + 1) * Real.sqrt (Fintype.card σ₀) := by
      rw [← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)]
      exact (le_abs_self _).trans (Real.abs_le_sqrt hp)
    have hNormYTriangle : norm2 (S.st.y.Y X) ≤ dist (S.st.y.Y X) ((StructuralData.stack fun α => (S.st.ζ α).toStructuralData).Y X) +
        norm2 ((StructuralData.stack fun α => (S.st.ζ α).toStructuralData).Y X) := by
      unfold norm2
      exact dist_triangle _ _ _
    nlinarith
  · have h0 : familyNorm S.st.y = 0 := by
      unfold familyNorm
      rw [dif_neg hX]
    rw [h0]
    exact mul_nonneg (by positivity) hc

end ZetaTheory.DefectVanishesOn.BlockApproximation
