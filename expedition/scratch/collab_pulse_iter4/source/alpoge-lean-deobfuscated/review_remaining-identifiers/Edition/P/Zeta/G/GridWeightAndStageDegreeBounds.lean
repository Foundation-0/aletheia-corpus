/- Reading edition
Bounds the top grid scale and profile weight, then estimates the stage degree using the
family size, depth, side length, and additive error.
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.B.BlockApproximationParameterSelection
public import P.Zeta.W.WeightSplittingAndTaperedBlocks

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.StageDegreeEstimates2

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.DefectVanishesOn ZetaTheory.DefectVanishesOn.BlockApproximation

open Classical

theorem step_of_scale_bounds {c c' : ℕ} {Θ h η : ℝ} {sc : InfiniteDepthScaling} {n M M' : ℕ} (hs : ScaleBounds6 c Θ sc.T h sc.Y η n M)
    (hn : sc.n = n) (hc : c' ≤ c) (hM : M' ≤ M) : BandScaleBounds c' Θ sc h η M' where
  ge := hs.ge
  pow_le := le_trans (pow_le_pow_right₀ (by linarith [hs.ge]) hc) hs.pow_le
  names := le_trans (Nat.cast_le.mpr hM) hs.names
  eta := hs.eta
  hSymm := by rw [hn]; exact hs.hSymm
  hT := hs.hT
  hEtaPos7 := hs.hEtaPos7
  scaleEta_pos_le_one := hs.scaleEta_pos_le_one
  hNBound5 := by rw [hn]; exact hs.hNBound5

theorem exp_cutoff_mul_eta_le_two2 {η : ℝ} (hη : 0 < η) (hEtaLe : η ≤ 1 / 10000) : Real.exp (topScaleIndex η * η) ≤ 2 := by
  have h1 : (topScaleIndex η : ℝ) ≤ Real.log 1.8 / η + 1 := by
    unfold topScaleIndex; exact (Int.ceil_lt_add_one _).le
  have h2 : (topScaleIndex η : ℝ) * η ≤ Real.log 1.8 + η := by
    have := mul_le_mul_of_nonneg_right h1 hη.le
    rwa [add_mul, div_mul_cancel₀ _ hη.ne', one_mul] at this
  have h3 : Real.exp η * (1 - η) ≤ 1 := by
    have h5 := Real.add_one_le_exp (-η)
    have h4 : Real.exp η * Real.exp (-η) = 1 := by rw [← Real.exp_add]; simp
    nlinarith [mul_le_mul_of_nonneg_left h5 (Real.exp_pos η).le]
  calc Real.exp (topScaleIndex η * η) ≤ Real.exp (Real.log 1.8 + η) := Real.exp_le_exp.mpr h2
    _ = 1.8 * Real.exp η := by rw [Real.exp_add, Real.exp_log (by norm_num)]
    _ ≤ 2 := by nlinarith [mul_nonneg (Real.exp_pos η).le (by linarith : (0 : ℝ) ≤ 1 - η - 9 / 10)]

theorem topScaleIndex_nonneg {η : ℝ} (hη : 0 < η) : (0 : ℤ) ≤ topScaleIndex η := by
  unfold topScaleIndex
  exact Int.ceil_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) hη.le)

theorem grid_weight_le_depth (a : WeightSystem) (ha : ∀ j k, a j k ≤ 1) {η : ℝ} (hη : 0 < η) (hEtaLe : η ≤ 1 / 10000) (m : ℕ) :
    WeightSystem.wt a η m 0 (topScaleIndex η) ≤ m := by
  calc WeightSystem.wt a η m 0 (topScaleIndex η) ≤ m * (Real.exp (topScaleIndex η * η) - 1) :=
        wt_le_mul_exp_sub_one a ha hη.le m (topScaleIndex_nonneg hη)
    _ ≤ m * 1 := mul_le_mul_of_nonneg_left (by linarith [exp_cutoff_mul_eta_le_two2 hη hEtaLe]) (Nat.cast_nonneg _)
    _ = m := mul_one _

theorem depthProfile_le_one (f : ℤ → ℕ) (j : ℕ) (k : ℤ) : WeightSystem.indicatorBelow f j k ≤ 1 := by
  unfold WeightSystem.indicatorBelow
  split_ifs <;> simp

theorem stageDegreeBound_le_uniform_side {h η : ℝ} {m : ℕ} {Λ : Type} [Fintype Λ] (f : Λ → ℤ → ℕ) {e₀ side : ℕ} (E : ℝ) (hh : 0 ≤ h)
    (hη : 0 < η) (hEtaLe : η ≤ 1 / 10000) (he : e₀ ≤ side) :
    stageDegreeBound2 h η m f (fun s => if s = 0 then e₀ else side) E ≤
      h * (Fintype.card Λ * (m + 1)) * (m * (side * Real.log 2)) + h * (Fintype.card Λ * (m + 1)) * E := by
  unfold stageDegreeBound2
  have hcard : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = Fintype.card Λ * (m + 1) := by simp
  have hLogTwoNonneg : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hWeightProduct : ∀ α : Λ × Fin (m + 1), WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) *
      (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2 ≤ m * (side * Real.log 2) := by
    intro α
    have hw := grid_weight_le_depth (shiftedWeightSystem m f α) (fun j k => depthProfile_le_one _ j k) hη hEtaLe m
    have hw0 := wt_nonneg (shiftedWeightSystem m f α) hη.le m 0 (topScaleIndex η)
    have hs : (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) ≤ side := by
      simp only
      split_ifs
      · exact_mod_cast he
      · exact le_rfl
    have hs0 : (0 : ℝ) ≤ (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) := Nat.cast_nonneg _
    calc WeightSystem.wt (shiftedWeightSystem m f α) η m 0 (topScaleIndex η) *
          (((fun s => if s = 0 then e₀ else side) (α.2 : ℕ) : ℕ) : ℝ) * Real.log 2
        ≤ m * side * Real.log 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hw hs hs0 (Nat.cast_nonneg _)) hLogTwoNonneg
      _ = m * (side * Real.log 2) := by ring
  have hsum := Finset.sum_le_sum fun α (_ : α ∈ Finset.univ) => hWeightProduct α
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard] at hsum
  rw [hcard]
  have := mul_le_mul_of_nonneg_left hsum hh
  linarith
