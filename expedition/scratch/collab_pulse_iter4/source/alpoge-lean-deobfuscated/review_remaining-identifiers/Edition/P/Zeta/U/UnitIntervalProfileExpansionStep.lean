/- Reading edition
Uses band approximants to obtain expansion estimates for unit interval profiles with
explicit dependence on repetition counts, side length, and input errors.
-/

module
public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.G.GridProfileApproximantAssembly
public import P.Zeta.B.BlockApproximationParameterSelection
public import P.Zeta.B.BlockDataMonotonicityAndSizeBounds
public import P.Zeta.P.ProfileDataReindexing
public import P.Zeta.G.GridWeightAndStageDegreeBounds
public import P.Zeta.S.ScaleParameterMonotonicity

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.BlockApproximation

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

open Classical

theorem exists_unit_interval_expansion_step (hH : BandApproximantExists) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∀ cp : ℝ, 0 < cp →
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ C : ℝ, C₀ ≤ C → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (n m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ]
      [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side N₀ κ : ℕ) (E ρ o ε U δ : ℝ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → 1 ≤ x → sc.n = n → BandScaleBounds c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) →
    c * Real.log (h * sc.T) ≤ n → cp * m ≤ 3 * r → r < m → m ≤ n → UnitIntervalModel η f → (∀ ℓ k, f ℓ k ≤ m) →
    Θ ^ 25 ≤ ((N₀ * κ : ℕ) : ℝ) → ((N₀ * κ : ℕ) : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → e₀ ≤ side →
    side * Real.log 2 ≤ Θ → sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side →
    η ≤ (side * Real.log 2) ^ (-3 : ℝ) → 0 ≤ E →
    ((N₀ * κ : ℕ) : ℝ) * (h * (Fintype.card Λ * (m + 1)) * (m * (side * Real.log 2)) +
      h * (Fintype.card Λ * (m + 1)) * E) ≤ h * sc.T / 4 → ρ ≤ Θ →
    0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ →
    sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    stageDominates w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    Nonempty (BandExpansionData w sc h η ((Setup3 m r Λ × Fin N₀) × Fin κ) (fun α => shiftedHeight2 f α.1.1) (2 ^ side)
      (h * (∑ α : (Setup3 m r Λ × Fin N₀) × Fin κ, WeightSystem.wt (WeightSystem.indicatorBelow (shiftedHeight2 f α.1.1)) η m 0 (topScaleIndex η)) *
          (side * Real.log 2) +
        h * Fintype.card ((Setup3 m r Λ × Fin N₀) × Fin κ) * X₁ C n m r side E ε)
      (Θ ^ C * ((N₀ * κ : ℕ) : ℝ)) (errorBound6 N₀ κ sc.T o) (C * ε + PrimePowerApproximation.lowDigitSum sc 9) (3 * sc.n * Real.log sc.Y)
      (U - side * Real.log 2 - c * Real.log sc.T) (C * δ + PrimePowerApproximation.lowDigitSum sc 9)) := by
  obtain ⟨threshold3, hK⟩ := ZetaTheory.DefectVanishesOn.exists_grid_family_approximant hH
  refine ⟨threshold3, fun ce hce cp hcp => ?_⟩
  obtain ⟨C₁, hC₁, hK2⟩ := hK cp hcp
  refine ⟨C₁, hC₁, fun C hC => ?_⟩
  obtain ⟨c₁, hKTwoSpec⟩ := hK2 ce hce
  refine ⟨max c₁ 1, fun c hc => ?_⟩
  intro Θ B x w sc h η n m r Λ _ _ _ f e₀ side N₀ κ E ρ o ε U δ hs hx hn hS hCLogBound hCoeffEq hrm hmn hW hf hThetaN hTBound
    he hLogPowBound hY hη hE hLaVal hρ hε0 hkAux4 hONonneg hOBound4 hδ hUnitNondegenerate hParamSix hDirLatticeFormula
  have hc1 : c₁ ≤ c := le_trans (le_max_left _ _) hc
  have hCOneLeCReal : (c₁ : ℝ) ≤ c := by exact_mod_cast hc1
  have hcone : 1 ≤ c := le_trans (le_max_right _ _) hc
  obtain ⟨hTLower, hTLeH, -, -, -⟩ := scaling_and_theta_bounds hs hS hcone
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) hTLower
  have hOneLeH : (1 : ℝ) ≤ h := le_trans hOneLeT hTLeH
  have hHNonneg : (0 : ℝ) ≤ h := le_trans zero_le_one hOneLeH
  have hOneLeHT : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
  have hOneLeTheta : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.ge
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hLogHTNonneg : 0 ≤ Real.log (h * sc.T) := Real.log_nonneg hOneLeHT
  have hs₁ := ZetaTheory.SieveParams.IndexSize.scaleParameters_mono hx hc1 hs
  have hS₁ := scale_bounds_of_larger_theta hS hc1 le_rfl ((pow_le_pow_right₀ hOneLeTheta hc1).trans hS.pow_le) hS.names
  have hCMulLogHTLeN : (c₁ : ℝ) * Real.log (h * sc.T) ≤ n := le_trans (mul_le_mul_of_nonneg_right hCOneLeCReal hLogHTNonneg) hCLogBound
  have hProductLeTwoPowSide : sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c₁ ≤ 2 ^ side :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hOneLeHT hc1)
      (pow_nonneg (le_trans zero_le_one (one_le_y3 hs)) _)) hY
  have hScaledErrorLeQuarter : (((N₀ * κ : ℕ) : ℝ)) * stageDegreeBound2 h η m f (fun s => if s = 0 then e₀ else side) E ≤ h * sc.T / 4 :=
    le_trans (mul_le_mul_of_nonneg_left (ZetaTheory.DefectVanishesOn.StageDegreeEstimates2.stageDegreeBound_le_uniform_side f E hHNonneg hS.hEtaPos7 hS.scaleEta_pos_le_one he)
      (Nat.cast_nonneg _)) hLaVal
  obtain ⟨S⟩ := hKTwoSpec Θ B x w sc h η n m r Λ f e₀ side (N₀ * κ) E ρ o ε U δ hs₁ hn hS₁ hCMulLogHTLeN hCoeffEq hrm hmn hW hf
    hThetaN hTBound he hLogPowBound hProductLeTwoPowSide hη hE hScaledErrorLeQuarter hρ hε0 hkAux4 hONonneg hOBound4 hδ hUnitNondegenerate hParamSix hDirLatticeFormula
  let e : (Setup3 m r Λ × Fin N₀) × Fin κ ≃ Setup3 m r Λ × Fin (N₀ * κ) :=
    (Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv)
  obtain ⟨S'⟩ := exists_profile_data_reindex e S
  have hsum : ∑ α : (Setup3 m r Λ × Fin N₀) × Fin κ, WeightSystem.wt (WeightSystem.indicatorBelow (shiftedHeight2 f α.1.1)) η m 0 (topScaleIndex η) =
      ∑ β : Setup3 m r Λ × Fin (N₀ * κ), WeightSystem.wt (WeightSystem.indicatorBelow (shiftedHeight2 f β.1)) η m 0 (topScaleIndex η) :=
    Equiv.sum_comp e (fun β : Setup3 m r Λ × Fin (N₀ * κ) => WeightSystem.wt (WeightSystem.indicatorBelow (shiftedHeight2 f β.1)) η m 0 (topScaleIndex η))
  have hQ : 0 ≤ E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1 := by positivity
  have hcard : (Fintype.card ((Setup3 m r Λ × Fin N₀) × Fin κ) : ℝ) = Fintype.card Λ * (r + 1) * N₀ * κ := by
    simp only [Fintype.card_prod, Fintype.card_fin, card_tail_index m r Λ hrm]
    push_cast
    ring
  have hCardProdFin : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = Fintype.card Λ * (m + 1) := by simp
  have hX : C₁ * h * Fintype.card (Λ × Fin (m + 1)) * ((N₀ * κ : ℕ) : ℝ) *
        (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) ≤
      h * Fintype.card ((Setup3 m r Λ × Fin N₀) × Fin κ) * X₁ C n m r side E ε := by
    have hr1 : (0 : ℝ) < r + 1 := by positivity
    have hrhs : h * Fintype.card ((Setup3 m r Λ × Fin N₀) × Fin κ) * X₁ C n m r side E ε =
        C * (h * (Fintype.card Λ * (m + 1)) * (N₀ * κ) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) := by
      rw [hcard]
      unfold X₁
      field_simp
    rw [hrhs, hCardProdFin]
    push_cast
    have hnn : 0 ≤ h * (Fintype.card Λ * (m + 1)) * (N₀ * κ) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1) := by
      positivity
    calc _ = C₁ * (h * (Fintype.card Λ * (m + 1)) * (N₀ * κ) * (E + n ^ 2 + ε * n * (side * Real.log 2) ^ 2 + 1)) := by
          ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hC hnn
  have hR : Θ ^ C₁ * ((N₀ * κ : ℕ) : ℝ) ≤ Θ ^ C * ((N₀ * κ : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hOneLeTheta hC) (Nat.cast_nonneg _)
  have ho : Real.sqrt ((N₀ * κ : ℕ) : ℝ) * o + sc.T ^ (-(9 / 10 : ℝ)) ≤ errorBound6 N₀ κ sc.T o := by
    unfold errorBound6
    push_cast
    exact le_rfl
  have hEpsilonAddBound : C₁ * ε + PrimePowerApproximation.lowDigitSum sc 9 ≤ C * ε + PrimePowerApproximation.lowDigitSum sc 9 :=
    add_le_add (mul_le_mul_of_nonneg_right hC hε0) le_rfl
  have hDeltaAddBound : C₁ * δ + PrimePowerApproximation.lowDigitSum sc 9 ≤ C * δ + PrimePowerApproximation.lowDigitSum sc 9 :=
    add_le_add (mul_le_mul_of_nonneg_right hC hδ) le_rfl
  have hU : U - side * Real.log 2 - c * Real.log sc.T ≤ U - side * Real.log 2 - c₁ * Real.log sc.T :=
    sub_le_sub le_rfl (mul_le_mul_of_nonneg_right hCOneLeCReal hLogTNonneg)
  exact nonempty_of_relaxed_profile_bounds S' (by rw [hsum]; first | exact add_le_add le_rfl hX | linarith [hX]) hR ho hEpsilonAddBound hU hDeltaAddBound

end ZetaTheory.DefectVanishesOn.BlockApproximation
