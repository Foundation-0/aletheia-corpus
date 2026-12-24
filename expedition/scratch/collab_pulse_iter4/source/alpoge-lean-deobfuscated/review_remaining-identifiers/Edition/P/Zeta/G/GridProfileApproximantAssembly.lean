/- Reading edition
Assuming the band approximant hypothesis, produces constants and, for admissible grid data
on a finite index family, an approximant whose radius, error and valuation bounds are
explicit powers of the scale.
-/

module

public import P.Zeta.R.RestrictWitnessToPositiveLevels
public import P.Zeta.G.GridTransferWithCutOutExponent
public import P.Zeta.G.GridDegreeBudgetAndCardinality
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

theorem exists_grid_family_approximant (hH : BandApproximantExists) : ∃ threshold3 : ℕ, ∀ cp : ℝ, 0 < cp → ∃ C : ℝ, 1 ≤ C ∧ ∀ ce : ℕ, threshold3 ≤ ce → ∃ c : ℕ,
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (n m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ]
      [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side N : ℕ) (E ρ o ε U δ : ℝ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → sc.n = n → BandScaleBounds c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) →
    c * Real.log (h * sc.T) ≤ n → cp * m ≤ 3 * r → r < m → m ≤ n → UnitIntervalModel η f → (∀ ℓ k, f ℓ k ≤ m) →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → e₀ ≤ side → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ E → N * stageDegreeBound2 h η m f (fun s => if s = 0 then e₀ else side) E ≤ h * sc.T / 4 → ρ ≤ Θ →
    0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    stageDominates w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    Nonempty (BandExpansionData w sc h η (Setup3 m r Λ × Fin N) (fun α => shiftedHeight2 f α.1) (2 ^ side)
      (h * (∑ α : Setup3 m r Λ × Fin N, WeightSystem.wt (WeightSystem.indicatorBelow (shiftedHeight2 f α.1)) η m 0 (topScaleIndex η)) *
          (side * Real.log 2) +
        C * h * Fintype.card (Λ × Fin (m + 1)) * N * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1))
      (Θ ^ C * N) (Real.sqrt N * o + sc.T ^ (-(9 / 10 : ℝ))) (C * ε + PrimePowerApproximation.lowDigitSum sc 9) (3 * sc.n * Real.log sc.Y)
      (U - side * Real.log 2 - c * Real.log sc.T) (C * δ + PrimePowerApproximation.lowDigitSum sc 9)) := by
  obtain ⟨thresholdA, hA⟩ := GridAssembly.approximation_of_band_approximant_exists hH
  obtain ⟨thresholdB, hB⟩ := GridAssembly.exists_grid_transfer_for_exponent hH
  refine ⟨max thresholdA thresholdB, fun cp hcp => ?_⟩
  obtain ⟨ceThreshold, hCB, hB1⟩ := hB (3 / cp) (by positivity)
  refine ⟨ceThreshold + 2, by linarith, fun ce hce => ?_⟩
  obtain ⟨combinedOffset, hA1⟩ := hA ce (le_trans (le_max_left _ _) hce)
  obtain ⟨relationDegreeBound, hRelationBound⟩ := hB1 ce (le_trans (le_max_right _ _) hce)
  refine ⟨max (max combinedOffset relationDegreeBound) 1, ?_⟩
  intro Θ B x w sc h η n m r Λ _ _ _ f e₀ side N E ρ o ε U δ hProdCompat hn hSBasic hWeightedExtensionBounds hCpLt hrm hmn hAdmissible hfm hN1 hN2
    he0 hNValid hY hη hE hNDLeHalfHT hρ hε0 hkAux4 hONonneg hOBound4 hδ hUnitNondegenerate hParamSix hDirLatticeFormula
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith [hSBasic.ge]
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ hOneLeTheta) hSBasic.pow_le
  have hh : 0 ≤ h := le_trans (pow_nonneg (by linarith) _) hProdCompat.hPowLeH
  have hOneLeN : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hOneLeTheta) hN1
  have hNNonneg : (0 : ℝ) ≤ N := by linarith
  have hNNeZero : (N : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < N).ne'
  have hM1 : (1 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := by exact_mod_cast Fintype.card_pos
  haveI : Nonempty (Setup3 m r Λ) :=
    ⟨⟨(Classical.arbitrary Λ, Fin.last m), by simp only [Fin.val_last]; omega⟩⟩
  have hCombinedParameters : BandScaleBounds (max (max combinedOffset relationDegreeBound) 1) Θ sc h η (Fintype.card (Setup3 m r Λ ⊕ GridAssembly.InteriorBandIndex m r Λ)) :=
    { hSBasic with names := le_trans (by exact_mod_cast GridAssembly.card_sum_le_card_prod m r Λ) hSBasic.names }
  have hUnitIntervalModel : UnitIntervalModel η (GridAssembly.hPSpec5 (m := m) (r := r) f) := by
    intro α k hk
    rcases α with a | i
    · refine hAdmissible a.1.1 k (fun h0 => hk ?_)
      show f a.1.1 k + (a.1.2 : ℕ) - m = 0
      have := a.1.2.is_le
      omega
    · refine hAdmissible i.1.1 k (fun h0 => hk ?_)
      show f i.1.1 k + (i.1.2 : ℕ) - m = 0
      have := i.1.2.is_le
      omega
  have hIndexLeM : ∀ α k, GridAssembly.hPSpec5 (m := m) (r := r) f α k ≤ m := by
    intro α k
    rcases α with a | i
    · show f a.1.1 k + (a.1.2 : ℕ) - m ≤ m
      have := hfm a.1.1 k
      have := a.1.2.is_le
      omega
    · show f i.1.1 k + (i.1.2 : ℕ) - m ≤ m
      have := hfm i.1.1 k
      have := i.1.2.is_le
      omega
  obtain ⟨s, hs⟩ := hA1 (max (max combinedOffset relationDegreeBound) 1) (le_trans (le_max_left _ _) (le_max_left _ _)) Θ B x w sc h η n m r Λ f e₀ side N E ρ o ε U δ
    hProdCompat hn hSBasic hWeightedExtensionBounds hrm hmn hAdmissible hfm hN1 hN2 he0 hNValid hY hη hE hNDLeHalfHT hρ hε0 hkAux4 hONonneg hOBound4 hδ hUnitNondegenerate hParamSix hDirLatticeFormula
  have hNMulHDivN : (N : ℝ) * (h / N) = h := by field_simp
  have hD0 : 0 ≤ stageDegreeBound2 h η m f (fun s => if s = 0 then e₀ else side) E + h / N :=
    add_nonneg (GridAssembly.stage_degree_bound_nonneg f _ hh hSBasic.hEtaPos7 hE) (div_nonneg hh hNNonneg)
  have hScaledSumLe : (N : ℝ) * (stageDegreeBound2 h η m f (fun s => if s = 0 then e₀ else side) E + h / N) ≤ h * sc.T / 2 := by
    have hThetaLeT : Θ ≤ sc.T := le_trans (le_self_pow₀ hOneLeTheta (by omega)) hSBasic.pow_le
    have : h * 4 ≤ h * sc.T := mul_le_mul_of_nonneg_left (by linarith [hSBasic.ge]) hh
    rw [mul_add, hNMulHDivN]
    linarith
  obtain ⟨K⟩ := hRelationBound (max (max combinedOffset relationDegreeBound) 1) (le_trans (le_max_right _ _) (le_max_left _ _)) Θ B x w sc h η n m (Setup3 m r Λ) (GridAssembly.InteriorBandIndex m r Λ)
    (GridAssembly.hPSpec5 (m := m) (r := r) f) side N (stageDegreeBound2 h η m f (fun s => if s = 0 then e₀ else side) E + h / N) o ε U δ
    hProdCompat hn hCombinedParameters hWeightedExtensionBounds hmn hUnitIntervalModel hIndexLeM (GridAssembly.card_sum_le_mul_card_special hcp Λ hCpLt hrm) hN1 hN2 hNValid hY hη hD0 hScaledSumLe
    hε0 hkAux4 hONonneg hOBound4 hδ hUnitNondegenerate hParamSix s hs
  have hWeightSumEq : (∑ α : Setup3 m r Λ × Fin N, WeightSystem.wt (WeightSystem.indicatorBelow (shiftedHeight2 f α.1)) η m 0 (topScaleIndex η)) =
      N * ∑ α : Setup3 m r Λ, WeightSystem.wt (WeightSystem.indicatorBelow (shiftedHeight2 f α)) η m 0 (topScaleIndex η) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
  have hsplit := GridAssembly.stage_degree_bound_split (h := h) (η := η) (r := r) f e₀ side E hfm hrm
  have hSumCardLe : (Fintype.card (Setup3 m r Λ ⊕ GridAssembly.InteriorBandIndex m r Λ) : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) := by
    exact_mod_cast GridAssembly.card_sum_le_card_prod m r Λ
  have hEpsLogSqNonneg : 0 ≤ ε * n * ((side : ℝ) * Real.log 2) ^ 2 :=
    mul_nonneg (mul_nonneg hε0 (Nat.cast_nonneg n)) (sq_nonneg _)
  have hX1 : (1 : ℝ) ≤ (n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1 := by
    nlinarith [sq_nonneg (n : ℝ)]
  have hOneLeProduct : (1 : ℝ) ≤ Fintype.card (Λ × Fin (m + 1)) * N *
      ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hM1 hOneLeN) hX1
  have f1 : h ≤ h * (Fintype.card (Λ × Fin (m + 1)) * N *
      ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) := le_mul_of_one_le_right hh hOneLeProduct
  have f2 : (ceThreshold * h) * (Fintype.card (Setup3 m r Λ ⊕ GridAssembly.InteriorBandIndex m r Λ) : ℝ) *
        (N * ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) ≤
      (ceThreshold * h) * (Fintype.card (Λ × Fin (m + 1)) : ℝ) *
        (N * ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) := by
    apply mul_le_mul_of_nonneg_right _ (mul_nonneg hNNonneg (by linarith))
    exact mul_le_mul_of_nonneg_left hSumCardLe (mul_nonneg (by linarith) hh)
  have hCardProductNonneg : 0 ≤ h * Fintype.card (Λ × Fin (m + 1)) * N * E :=
    mul_nonneg (mul_nonneg (mul_nonneg hh (by linarith)) hNNonneg) hE
  have hScaledProductNonneg : 0 ≤ ceThreshold * (h * Fintype.card (Λ × Fin (m + 1)) * N * E) := mul_nonneg (by linarith) hCardProductNonneg
  have hHProductNonneg : 0 ≤ h * (Fintype.card (Λ × Fin (m + 1)) * N *
      ((n : ℝ) ^ 2 + ε * n * ((side : ℝ) * Real.log 2) ^ 2 + 1)) := by linarith
  have hD : (N : ℝ) * (stageDegreeBound2 h η m f (fun s => if s = 0 then e₀ else side) E + h / N) -
        N * h * (∑ i : GridAssembly.InteriorBandIndex m r Λ, WeightSystem.wt (WeightSystem.indicatorBelow (GridAssembly.hPSpec5 (m := m) (r := r) f (Sum.inr i))) η m 0 (topScaleIndex η)) *
          (side * Real.log 2) +
        ceThreshold * h * Fintype.card (Setup3 m r Λ ⊕ GridAssembly.InteriorBandIndex m r Λ) * N *
          (n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ≤
      h * (∑ α : Setup3 m r Λ × Fin N, WeightSystem.wt (WeightSystem.indicatorBelow (shiftedHeight2 f α.1)) η m 0 (topScaleIndex η)) *
          (side * Real.log 2) +
        (ceThreshold + 2) * h * Fintype.card (Λ × Fin (m + 1)) * N * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) := by
    rw [hWeightSumEq, hsplit]
    linarith [f1, f2, hCardProductNonneg, hScaledProductNonneg, hHProductNonneg, hNMulHDivN]
  have hR : Θ ^ ceThreshold * N ≤ Θ ^ (ceThreshold + 2) * N :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hOneLeTheta (by linarith)) hNNonneg
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hDegreeLeMax : (relationDegreeBound : ℝ) ≤ ((max (max combinedOffset relationDegreeBound) 1 : ℕ) : ℝ) := by exact_mod_cast le_trans (le_max_right combinedOffset relationDegreeBound) (le_max_left _ 1)
  have hU' : U - side * Real.log 2 - ((max (max combinedOffset relationDegreeBound) 1 : ℕ) : ℝ) * Real.log sc.T ≤
      U - side * Real.log 2 - relationDegreeBound * Real.log sc.T := by
    have := mul_le_mul_of_nonneg_right hDegreeLeMax hLogTNonneg
    linarith
  obtain ⟨st', hy⟩ := HasLocalProductExpansion.mono hD hR le_rfl (by linarith : ceThreshold * ε + PrimePowerApproximation.lowDigitSum sc 9 ≤ (ceThreshold + 2) * ε + PrimePowerApproximation.lowDigitSum sc 9) K.st
  refine ⟨⟨st', ?_⟩⟩
  rw [hy]
  exact ZetaTheory.WeightedStepFiberCompatibility.dominance_mono_upper_error hU' (by linarith : ceThreshold * δ + PrimePowerApproximation.lowDigitSum sc 9 ≤ (ceThreshold + 2) * δ + PrimePowerApproximation.lowDigitSum sc 9) K.abv

end ZetaTheory.DefectVanishesOn
