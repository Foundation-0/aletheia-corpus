/- Reading edition
Uses support in the interval (h, 1.8h] and binary step values to bound the self energy of
shifted weights by r log 1.8.
-/

module
public import P.Zeta.S.SelectedThresholdProfileConcentration
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.P.PrimePowerApproximationConditions
public import P.Zeta.P.PairedResidueBoxTransformations
public import P.ZeroEstimates.W.WeightPairingNormEstimates
public import P.ZeroEstimates.L.LevelDigitQuotientEstimate

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.towerOutputBound.ShiftedWeightEnergy

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.MatrixExpBound

theorem integral_div_le_log_of_support {h c : ℝ} (hh : 0 < h) (hc : 1 ≤ c) {f : ℝ → ℝ} (hErrorNonneg19 : ∀ μ, 0 ≤ f μ)
    (hf1 : ∀ μ, f μ ≤ 1) (hs : ∀ μ, 0 < μ → f μ ≠ 0 → h < μ ∧ μ ≤ c * h) :
    ∫ μ in Set.Ioi (0 : ℝ), f μ / μ ≤ Real.log c := by
  have hch : h ≤ c * h := le_mul_of_one_le_left hh.le hc
  have hI : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc h (c * h)) := by
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc h (c * h)) =>
      (ne_of_gt (lt_of_lt_of_le hh hμ.1))).integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
  have hg : Integrable ((Set.Ioc h (c * h)).indicator fun μ : ℝ => μ⁻¹) (volume.restrict (Set.Ioi 0)) :=
    (hI.integrable_indicator measurableSet_Ioc).restrict
  calc ∫ μ in Set.Ioi (0 : ℝ), f μ / μ
      ≤ ∫ μ in Set.Ioi (0 : ℝ), (Set.Ioc h (c * h)).indicator (fun μ : ℝ => μ⁻¹) μ := by
        refine integral_mono_of_nonneg ?_ hg ?_
        · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
          exact div_nonneg (hErrorNonneg19 μ) (le_of_lt hμ)
        · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
          have hμ0 : (0 : ℝ) < μ := hμ
          show f μ / μ ≤ _
          by_cases h0 : f μ = 0
          · rw [h0, zero_div]
            exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (hh.trans hx.1))) μ
          · rw [Set.indicator_of_mem (show μ ∈ Set.Ioc h (c * h) from hs μ hμ0 h0), div_eq_mul_inv]
            calc f μ * μ⁻¹ ≤ 1 * μ⁻¹ := by gcongr; exact hf1 μ
              _ = μ⁻¹ := one_mul _
    _ = ∫ μ in Set.Ioc h (c * h), μ⁻¹ := by
        have hsub : Set.Ioc h (c * h) ∩ Set.Ioi 0 = Set.Ioc h (c * h) :=
          Set.inter_eq_left.2 fun μ hμ => Set.mem_Ioi.2 (hh.trans hμ.1)
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc, hsub]
    _ = Real.log c := by
        rw [← intervalIntegral.integral_of_le hch, integral_inv_of_pos hh (hh.trans_le hch),
          mul_div_assoc, div_self hh.ne', mul_one]

theorem shifted_step_eq_one_and_support {h η : ℝ} (hh : 0 < h) (hη : 0 < η) {r : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ} (hW : UnitIntervalModel η f)
    (hf : ∀ ℓ k, f ℓ k ≤ r) (α : Λ × Fin (r + 1)) (j : ℕ) (μ : ℝ)
    (hNonzero : (shiftedWeightSystem r f α).toBoundedStep h η j μ ≠ 0) :
    (shiftedWeightSystem r f α).toBoundedStep h η j μ = 1 ∧ j < r ∧ h < μ ∧ μ ≤ 1.8 * h := by
  unfold WeightSystem.toBoundedStep at hNonzero ⊢
  split_ifs at hNonzero ⊢ with hμ
  · set k : ℤ := ⌈Real.log (μ / h) / η⌉ - 1 with hk
    unfold shiftedWeightSystem WeightSystem.indicatorBelow at hNonzero ⊢
    split_ifs at hNonzero ⊢ with hj
    · have hs := α.2.isLt
      have hd : f α.1 k ≠ 0 := by
        intro h0
        unfold shiftedProfile3 at hj
        rw [h0] at hj
        omega
      obtain ⟨hKNonneg, hKUpperBound⟩ := hW α.1 k hd
      have hdl : shiftedProfile3 r f α k ≤ r := by
        unfold shiftedProfile3
        have := hf α.1 k
        omega
      have hMuDivHPos : 0 < μ / h := div_pos hμ hh
      refine ⟨rfl, lt_of_lt_of_le hj hdl, ?_, ?_⟩
      · have h1 : (k : ℝ) < Real.log (μ / h) / η := by
          have := Int.ceil_lt_add_one (Real.log (μ / h) / η)
          rw [hk]
          push_cast
          linarith
        have hKRealNonneg : (0 : ℝ) ≤ k := by exact_mod_cast hKNonneg
        have h2 : 0 < Real.log (μ / h) := by
          have := (lt_div_iff₀ hη).1 h1
          nlinarith
        have h3 : 1 < μ / h := by
          by_contra hc
          exact absurd (Real.log_nonpos hMuDivHPos.le (not_lt.1 hc)) (not_le.2 h2)
        rwa [one_lt_div hh] at h3
      · have h1 : Real.log (μ / h) / η ≤ (k : ℝ) + 1 := by
          rw [hk]
          push_cast
          simpa using Int.le_ceil (Real.log (μ / h) / η)
        have h2 : Real.log (μ / h) ≤ (k + 1) * η := by rwa [div_le_iff₀ hη] at h1
        have h3 : μ / h ≤ Real.exp ((k + 1) * η) := by
          rw [← Real.exp_log hMuDivHPos]
          exact Real.exp_le_exp.2 h2
        have h4 := h3.trans hKUpperBound
        rwa [div_le_iff₀ hh] at h4
    · exact absurd rfl hNonzero
  · exact absurd rfl hNonzero

theorem shifted_self_energy_le {h η : ℝ} (hh : 0 < h) (hη : 0 < η) {r : ℕ} {Λ : Type} {f : Λ → ℤ → ℕ}
    (hW : UnitIntervalModel η f) (hf : ∀ ℓ k, f ℓ k ≤ r) (α : Λ × Fin (r + 1)) (N : ℕ) :
    crossEnergy N ((shiftedWeightSystem r f α).toBoundedStep h η) ((shiftedWeightSystem r f α).toBoundedStep h η) ≤ r * Real.log 1.8 := by
  have hl : 0 ≤ Real.log 1.8 := Real.log_nonneg (by norm_num)
  have hStepIntegralBound : ∀ j, ∫ μ in Set.Ioi (0 : ℝ),
      ((shiftedWeightSystem r f α).toBoundedStep h η j μ : ℝ) * (shiftedWeightSystem r f α).toBoundedStep h η j μ / μ ≤
        if j < r then Real.log 1.8 else 0 := by
    intro j
    split_ifs with hj
    · refine integral_div_le_log_of_support hh (by norm_num)
        (fun μ => mul_nonneg ((shiftedWeightSystem r f α).toBoundedStep h η j μ).2 ((shiftedWeightSystem r f α).toBoundedStep h η j μ).2)
        (fun μ => ?_) (fun μ _ h0 => ?_)
      · by_cases h0 : (shiftedWeightSystem r f α).toBoundedStep h η j μ = 0
        · simp [h0]
        · rw [(shifted_step_eq_one_and_support hh hη hW hf α j μ h0).1]
          simp
      · have hStepNeZero : (shiftedWeightSystem r f α).toBoundedStep h η j μ ≠ 0 := by
          intro e
          apply h0
          simp [e]
        exact (shifted_step_eq_one_and_support hh hη hW hf α j μ hStepNeZero).2.2
    · have h0 : ∀ μ, (shiftedWeightSystem r f α).toBoundedStep h η j μ = 0 := fun μ => by
        by_contra hNonzero
        exact hj (shifted_step_eq_one_and_support hh hη hW hf α j μ hNonzero).2.1
      simp [h0]
  unfold crossEnergy
  calc ∑ j ∈ Finset.range N, ∫ μ in Set.Ioi (0 : ℝ),
        ((shiftedWeightSystem r f α).toBoundedStep h η j μ : ℝ) * (shiftedWeightSystem r f α).toBoundedStep h η j μ / μ
      ≤ ∑ j ∈ Finset.range N, (if j < r then Real.log 1.8 else 0) :=
        Finset.sum_le_sum fun j _ => hStepIntegralBound j
    _ ≤ ∑ j ∈ Finset.range r, Real.log 1.8 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => hl)
        simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢
        exact hj.2
    _ = r * Real.log 1.8 := by simp

theorem shifted_expansion_energy_estimate {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {n h₀ : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {qs : ℕ} [NeZero qs] {D R o ε : ℝ} (hT : PrimePowerApproximation.isAdmissible2 sc) (hh : 1 ≤ h) (hη : 0 < η)
    (eta_le_one_div_fifty : η ≤ 1 / 10 ^ 4) (hε : 0 ≤ ε)
    (s : ZetaTheory.WeightedStepFiberCompatibility.HasLocalProductExpansion w sc h η (ZetaTheory.MatrixExpBound.shiftedWeightSystem n (taggedThresholdCount η (1 / 20) n h₀ (Φ := Φ))) (fun _ => qs) D R o ε) :
    TransferCertificate.familyNorm s.y ≤ ε * Real.sqrt (Fintype.card (TaggedSmallIndex Φ (1 / 20) n h₀ × Fin (n + 1))) +
      Real.sqrt (Fintype.card (TaggedSmallIndex Φ (1 / 20) n h₀ × Fin (n + 1)) * (n + 1)) := by
  have hInvTLeOne : 1 / sc.T ≤ 1 := by
    have h1 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
    exact (div_le_one (by linarith)).2 h1
  have hW := selected_counts_unit_interval_model (r := n) (h₀ := h₀) (Φ := Φ) hη (by norm_num : (0 : ℝ) < 1 / 20) le_rfl
  have hl : Real.log 1.8 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1.8)
    linarith
  have hcell : ∀ α, ControlledApprox (s.ζ α).toStructuralData (TransferCertificate.topPath : StructuralData w (ZMod qs)) (Real.sqrt (n + 1)) := by
    intro α X hX
    have h1 := (abs_le.1 ((s.good α).norm_sq_eq_weighted_step_sum X hX)).2
    have h2 := shifted_self_energy_le (lt_of_lt_of_le one_pos hh) hη hW (selected_count_le_rank η (1 / 20) n h₀) α sc.n
    have h3 : norm2 ((s.ζ α).Y X) ^ 2 ≤ n + 1 := by
      have := mul_le_of_le_one_right (Nat.cast_nonneg n : (0 : ℝ) ≤ n) hl
      linarith
    show norm2 ((s.ζ α).Y X) ≤ _
    exact (le_abs_self _).trans (Real.abs_le_sqrt h3)
  have hpi := ControlledApprox.stack hcell
  unfold familyNorm
  split_ifs with hX
  · have hy := s.controlled_approx_of_same_point _ hX.choose_spec
    have hp := hpi _ hX.choose_spec
    have hz : (StructuralData.stack fun _ : TaggedSmallIndex Φ (1 / 20) n h₀ × Fin (n + 1) => (TransferCertificate.topPath : StructuralData w (ZMod qs))).Y
        hX.choose = 0 := boxSum_zero2 _
    have hsum : ∑ _ : TaggedSmallIndex Φ (1 / 20) n h₀ × Fin (n + 1), Real.sqrt (n + 1) ^ 2 =
        Fintype.card (TaggedSmallIndex Φ (1 / 20) n h₀ × Fin (n + 1)) * ((n : ℝ) + 1) := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.sq_sqrt (by positivity)]
    rw [hz, hsum] at hp
    calc norm2 (s.y.Y hX.choose) = dist (s.y.Y hX.choose) 0 := rfl
      _ ≤ dist (s.y.Y hX.choose) ((StructuralData.stack fun α => (s.ζ α).toStructuralData).Y hX.choose) +
          dist ((StructuralData.stack fun α => (s.ζ α).toStructuralData).Y hX.choose) 0 := dist_triangle _ _ _
      _ ≤ _ := add_le_add hy hp
  · positivity

end ZetaTheory.SieveParams.towerOutputBound.ShiftedWeightEnergy
