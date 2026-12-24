/- Reading edition
Transports local product expansions along equal moduli and combines the truncation,
scaling and movement constants to prove the main iteration statement.
-/

module
public import P.Zeta.I.IterationHypothesesAndDerivedData
public import P.Zeta.P.ProfileConstructionInputStatements
public import P.Zeta.D.DyadicRefinementAndDominanceTransfer
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.S.SharedIntervalParameterMonotonicity

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.MatrixExpBound
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.ProfileFamilyConstruction

theorem HasLocalProductExpansion.congr_modulus {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {σ : Type} [Fintype σ] [DecidableEq σ] {P : σ → WeightSystem}
    {q q' : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q' α)] {D R o ε : ℝ} (hq : q = q')
    (s : HasLocalProductExpansion w sc h η P q D R o ε) :
    ∃ s' : HasLocalProductExpansion w sc h η P q' D R o ε, ∀ (p : σ → ℕ → ℝ → ℝ≥0) (lo U δ : ℝ),
      PrimePowerApproximation.UniformStackApproximation sc p s.y lo U δ → PrimePowerApproximation.UniformStackApproximation sc p s'.y lo U δ := by
  subst hq
  exact ⟨s, fun _ _ _ _ h => h⟩

theorem iteration_statement_holds (hH : ZeroEstimates.BandApproximantExists) (hL : DyadicRefinementTransfer hH) : StageExponentGrowth := by
  obtain ⟨baseThreshold, hBaseThresholdSpec⟩ := truncation_step_of_hypotheses hH hL
  obtain ⟨restrictConst, hRRestrict⟩ := scaling_step_of_hypotheses
  obtain ⟨cS, hSc⟩ := scale_transfer
  intro c₁
  obtain ⟨c₂, c, hnum⟩ := exists_constants_derived_data baseThreshold restrictConst cS (max c₁ (4 * baseThreshold + 20)) (le_max_right _ _)
  refine ⟨max c₂ c₁, c, ?_⟩
  intro Θ hΘ w sc h η m Λ _ _ _ f e e' G E ρ o ε lo U δ zc hm hJoin hf hee he0 hG hGapLe hFloor hMError hρ hENonneg hE hε
    hErrorNonneg18 ho hq hScale36 hlo hLoCubeLe hU hδ hScaledSum4 hXAux13 hIndexLower3 hsup hEnv hM S
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPos : (0 : ℝ) < Θ := by linarith
  have hG' : Θ ^ c₂ ≤ 2 ^ G := (Real.rpow_le_rpow_of_exponent_le hOneLeTheta (le_max_left _ _)).trans hG
  have hEpsLeThetaNegOne : ε ≤ Θ ^ (-c₁) := hε.trans (Real.rpow_le_rpow_of_exponent_le hOneLeTheta (neg_le_neg (le_max_right _ _)))
  have hε' : ε ≤ Θ ^ (-c₂) := hε.trans (Real.rpow_le_rpow_of_exponent_le hOneLeTheta (neg_le_neg (le_max_left _ _)))
  have hc₁ : Θ ^ (-(max c₁ (4 * baseThreshold + 20))) ≤ Θ ^ (-c₁) :=
    Real.rpow_le_rpow_of_exponent_le hOneLeTheta (neg_le_neg (le_max_left _ _))
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le (by positivity) hEnv.prime_power_scale_of_bounds.1
  have hhNonneg : 0 ≤ h := by
    have h1 : (0 : ℝ) ≤ sc.T ^ c := by positivity
    exact h1.trans hEnv.threshold_le_half
  have hSqrtCardNonneg : (0 : ℝ) ≤ Real.sqrt (Fintype.card (Λ × Fin (m + 1))) := Real.sqrt_nonneg _
  have ho₁ : 0 ≤ o₁ sc := by unfold o₁ PrimePowerApproximation.lowDigitSum; positivity
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  ·
    have hExpEq : ∀ α : Λ × Fin (0 + 1), e' α.2 = e α.2 := fun α => by
      rw [Fin.fin_one_eq_zero α.2]; exact he0
    have hq' : (dyadicModulus 0 e : Λ × Fin (0 + 1) → ℕ) = dyadicModulus 0 e' := funext fun α => by simp only [dyadicModulus, hExpEq α]
    obtain ⟨hExpansion33, hExpansionBound2⟩ := HasLocalProductExpansion.congr_modulus hq' S
    have hD : stageDegreeBound2 h η 0 f e E ≤ stageDegreeBound2 h η 0 f e' (E + 1 / Θ) := by
      unfold stageDegreeBound2
      simp only [hExpEq]
      have : 0 ≤ h * (Fintype.card (Λ × Fin (0 + 1)) : ℝ) * (1 / Θ) := by positivity
      nlinarith
    obtain ⟨hFirst20, hy2⟩ := HasLocalProductExpansion.mono (D' := stageDegreeBound2 h η 0 f e' (E + 1 / Θ))
      (R' := Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (0 + 1)))) (o' := 2 * o + sc.T⁻¹) (ε' := Θ ^ (-c₁)) hD
      (mul_le_mul_of_nonneg_right (hρ.trans (le_self_pow₀ hOneLeTheta (by norm_num))) hSqrtCardNonneg) (by have := inv_nonneg.mpr hTPos.le; linarith)
      hEpsLeThetaNegOne hExpansion33
    refine ⟨hFirst20, fun hResult7 => ?_⟩
    rw [hy2]
    refine dominance_mono_upper_error (by have : (0 : ℝ) ≤ Θ ^ 3 := (by positivity); linarith) ?_ (hExpansionBound2 _ _ _ _ hResult7)
    have : 0 ≤ Θ ^ 6 * (o + o₁ sc + Real.sqrt η) := by positivity
    linarith
  set ε₀ := max ε 0 with hε₀
  have hEpsZeroLeThetaNegTwo : ε₀ ≤ Θ ^ (-c₂) := max_le hε' (Real.rpow_nonneg hThetaPos.le _)
  have hyp : IterationHypotheses c₂ c Θ w sc h η m f e e' G E ρ o ε₀ lo U δ zc :=
    ⟨hΘ, hm, hJoin, hf, hee, he0, hG', hGapLe, hFloor, hMError, hρ, hENonneg, hE, hEpsZeroLeThetaNegTwo, hErrorNonneg18, ho, hq, hScale36, hlo, hLoCubeLe, hU, hδ,
      hScaledSum4, hXAux13, hIndexLower3, hsup, hEnv, hM⟩
  set e'' : ℕ → ℕ := fun s => if s ≤ m then e' s else e s with he''
  obtain ⟨L, hLSpec, hV, hF, hsum⟩ := exists_gap_admissible_schedule (m := m) (G := G) (e := e) (e' := e'')
    (fun s hs => by simp only [he'', if_pos hs]; exact hee s hs)
    (by simp only [he'', if_pos (Nat.zero_le m)]; exact he0)
    (fun s hs => by simp only [he'', if_neg (show ¬ s ≤ m by omega)])
    (fun s hs => hGapLe s hs)
  have hExtensionEq : ∀ s ≤ m, e'' s = e' s := fun s hs => by simp only [he'', if_pos hs]
  have hsum' : L.sum ≤ m * ∑ s ∈ Finset.range (m + 1), (e' s - e s) := by
    refine hsum.trans (le_of_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hExtensionEq s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
  have N := hnum hm1 hyp hLSpec hsum'
  have hNodeStep := hBaseThresholdSpec N.initialData
  have hRestrictShifted := hRRestrict (offsetBound2 := o + sc.T⁻¹ / 4) N.hRestriction5
  obtain ⟨hK1, hK2, hThree, hKLower, hTermAux, hTermBound, hNodeLower, hPowerBound, hKBound, hNodeBound, hNodeAux, hNodeUpper⟩ := N.errNonneg2
  have hRescaleOne : scaleWeights2 (1 : ℝ≥0) (shiftedWeightSystem m f) = shiftedWeightSystem m f := by
    funext α j k; simp [scaleWeights2]
  obtain ⟨localFactors, hExpansion⟩ := HasLocalProductExpansion.congr_weights_preserving_y hRescaleOne.symm S
  obtain ⟨initialExpansion, hy0⟩ := HasLocalProductExpansion.mono (D' := stageDegreeBound2 h η m f e E) (R' := ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1))))
    (o' := o) (ε' := ε₀) le_rfl le_rfl le_rfl (le_max_left _ _) localFactors
  have hSumEq : ∑ s ∈ Finset.range (m + 1), shiftedWeightSum η m f s * (((L.foldl incrementAt e s : ℕ) : ℝ) - e s) =
      ∑ s ∈ Finset.range (m + 1), shiftedWeightSum η m f s * ((e' s : ℝ) - e s) := by
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hF, hExtensionEq s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]
  have hBounds : ∀ α ≤ m, ((e 0 : ℝ) - 1) + 1 ≤ e α ∧ ((L.foldl incrementAt e α : ℕ) : ℝ) + 2 ≤ Θ + 2 := by
    intro α hα
    rw [hF, hExtensionEq α hα]
    exact N.width_params_exist α hα
  obtain ⟨hExpansion33, hExpansionBound2⟩ := iterate_truncation_scaling hNodeStep hRestrictShifted N.hNonneg40 N.etaPos N.hG N.one_le_initial hLSpec hV hBounds
    (A := 1) (by rw [NNReal.coe_one]; exact N.coe_sub_two_mul_of_le) le_rfl N.D_nonneg (by rw [hSumEq]; exact N.hDBound11)
    N.hRBound9 hErrorNonneg18 N.hOBound3 (le_max_right _ _) N.hErrorBound8 hK1 hK2 hTermAux hTermBound hNodeLower hPowerBound hThree hKLower le_rfl N.hUBound2
    hKBound hNodeBound hNodeAux hNodeUpper initialExpansion
  obtain ⟨A, hA⟩ : ∃ A : ℝ≥0, A = 1 - 2 * (L.sum : ℝ≥0) * smallWeight Θ := ⟨_, rfl⟩
  have hAEq : (A : ℝ) = 1 - 2 * L.sum * (smallWeight Θ : ℝ) := by rw [hA]; exact_mod_cast N.hCoeSub
  have hAPos : 0 < (A : ℝ) := by rw [hAEq]; linarith [N.coe_sub_two_mul_of_le]
  have hANeZero : A ≠ 0 := by intro h0; rw [h0] at hAPos; simp at hAPos
  set κ : ℝ≥0 := A⁻¹ with hκ
  have hKappaMulA : κ * A = 1 := by rw [hκ]; exact inv_mul_cancel₀ hANeZero
  have hKappaMul : (κ : ℝ) * (1 - 2 * L.sum * smallWeight Θ) = 1 := by rw [← hAEq]; exact_mod_cast hKappaMulA
  obtain ⟨hKappa, -, hKappaAux7, hRescaledDegreeBound, hKappaBound, hRescaledOffsetBound, hRescaleAux, fU, hFUSpec⟩ := N.hRescale3 κ hKappaMul
  have hRescaleInv : scaleWeights2 κ (scaleWeights2 (1 - 2 * (L.sum : ℝ≥0) * smallWeight Θ) (shiftedWeightSystem m f)) = shiftedWeightSystem m f := by
    funext α j k; simp only [scaleWeights2]; rw [← mul_assoc, ← hA, hKappaMulA, one_mul]
  have hModulusEq : ∀ α : Λ × Fin (m + 1), dyadicModulus m (L.foldl incrementAt e) α = dyadicModulus m e' α := by
    intro α; simp only [dyadicModulus, hF]; rw [hExtensionEq α.2 (Nat.lt_succ_iff.mp α.2.isLt)]
  have hLogEq : ∀ α : Λ × Fin (m + 1), Real.log (dyadicModulus m (L.foldl incrementAt e) α) = Real.log (2 ^ e' α.2) := by
    intro α; rw [hModulusEq]; simp [dyadicModulus]
  have hKappaLeTwo : (κ : ℝ) ≤ 2 := by
    have h1 : (κ : ℝ) * (1 / 2) ≤ (κ : ℝ) * (1 - 2 * L.sum * smallWeight Θ) :=
      mul_le_mul_of_nonneg_left (by linarith [N.coe_sub_two_mul_of_le]) κ.coe_nonneg
    linarith
  have hKappaLeT : 1 + (κ : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
    have hPowHundredth : ((10 : ℝ) ^ (5000 : ℕ)) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ (50 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast]
      norm_num
    have h3 : (3 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := by
      have hThreeLe : (3 : ℝ) ≤ (10 : ℝ) ^ (50 : ℕ) := by norm_num
      rw [← hPowHundredth] at hThreeLe
      exact hThreeLe.trans (Real.rpow_le_rpow (by positivity) hEnv.prime_power_scale_of_bounds.1 (by norm_num))
    linarith
  have hU₁ : U - (L.sum * (Real.log (thetaPowerCeil baseThreshold Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)) ≤ U := by
    have : 0 ≤ (L.sum : ℝ) * (Real.log (thetaPowerCeil baseThreshold Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T) := by
      positivity
    linarith
  obtain ⟨hFirst20, -, hScaleConclusion2⟩ := hSc (k₀ := 0) (k₁ := topScaleIndex η) (lo := lo)
    (U := U - (L.sum * (Real.log (thetaPowerCeil baseThreshold Θ) + 50 * Real.log sc.T) + L.length * (10 * Real.log sc.T)))
    (zc := zc) (z := (Θ + 2) * Real.log 2 + 1) (S := (h * sc.T) ^ 3) (S₁ := sc.T ^ 2) (deltaR := (sc.T ^ 2)⁻¹) κ
    hEnv.prime_power_scale_of_bounds hKappaAux7 (HasUniformWeightApproximations.mono (by linarith) hsup) N.hScaledWeightsWithinBounds
    (fun α => by rw [hLogEq]; exact N.hLogPowLower2 _ (Nat.lt_succ_iff.mp α.2.isLt))
    (fun α => by rw [hLogEq]; exact N.logBound5 _ (Nat.lt_succ_iff.mp α.2.isLt))
    N.initialData.logBound2 N.initialData.valLeOne N.initialData.rat (N.hRBound9.trans N.initialData.hSizeLeHalfS) N.initialData.hCardMulZLeS
    (by simpa only [hSumEq] using N.costBound) (fun α => by rw [hLogEq]; exact N.hU2 _ (Nat.lt_succ_iff.mp α.2.isLt)) N.hLoMargin hIndexLower3
    (by linarith [hyp.u_bound]) (fun α => by rw [hRescaleInv]; exact N.hWeightsWithinBounds α) hKappa hKappaLeT Fintype.card_pos hExpansion33
  obtain ⟨rescaledExpansion, hExpansion2⟩ := HasLocalProductExpansion.congr_weights_preserving_y hRescaleInv hFirst20
  obtain ⟨localData2, hLocalProduct⟩ := HasLocalProductExpansion.congr_modulus (q' := dyadicModulus m e') (funext hModulusEq) rescaledExpansion
  obtain ⟨restrictedFactors, hExpansionMono⟩ := HasLocalProductExpansion.mono (D' := stageDegreeBound2 h η m f e' (E + 1 / Θ))
    (R' := Θ ^ 3 * Real.sqrt (Fintype.card (Λ × Fin (m + 1)))) (o' := 2 * o + sc.T⁻¹) (ε' := Θ ^ (-c₁))
    (by simpa only [hSumEq] using hRescaledDegreeBound) hKappaBound hRescaledOffsetBound (hRescaleAux.trans hc₁) localData2
  refine ⟨restrictedFactors, fun hResult7 => ?_⟩
  have h0 : PrimePowerApproximation.UniformStackApproximation sc (boundedStepFamily h η (scaleWeights2 1 (shiftedWeightSystem m f))) initialExpansion.y lo U δ := by
    rw [hy0, hExpansion, hRescaleOne]; exact hResult7
  have h1 := hExpansionBound2 δ h0
  have h2 := hScaleConclusion2 _ h1
  rw [← hExpansion2, hRescaleInv] at h2
  have h4 := hLocalProduct _ _ _ _ h2
  rw [← hExpansionMono] at h4
  exact dominance_mono_upper_error fU (hFUSpec δ hδ) h4

end ZetaTheory.MatrixExpBound
