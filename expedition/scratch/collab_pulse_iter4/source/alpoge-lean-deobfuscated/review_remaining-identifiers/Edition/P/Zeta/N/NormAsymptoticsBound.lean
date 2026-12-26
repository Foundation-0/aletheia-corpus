/- Reading edition
Assuming band approximants exist, proves constants C and c giving a norm estimate for
window-indicator families with injective grid lifts and moduli at least the lift bound
times T^c.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.W.WindowFilterRefinement
public import P.ZeroEstimates.C.CombinedApproximantStabilityAndGramBounds
public import P.ZeroEstimates.P.PrimePowerDigitLayerReduction
public import P.PrimeCoordinates.L.LocalEntropyAndDisagreementBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter.NormAsymptotics

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells ZetaTheory.Filter

theorem exists_norm_asymptotic_bound (hH : BandApproximantExists) : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl logTwoSteps : ℕ),
      FilterParameterBounds C c sc g ε Θ r κ m N ϖ i₀ kl logTwoSteps →
    ∀ 𝓔 : Finset (CoordIndex2 κ m → ℤ), Function.Injective (gridLiftInt 𝓔 N) →
    ∀ radius9 : ℝ, (∀ x α, |(gridLiftInt 𝓔 N x α : ℝ)| ≤ radius9) → Real.log radius9 ≤ Θ ^ 2 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], (∀ i, radius9 * sc.T ^ c ≤ Q i) →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ J : ∀ α : CoordIndex2 κ m, w.VanishingWeights sc (Q α.2) (windowIndicatorSum g i₀ kl logTwoSteps α),
    ∀ (B' : SampleDomain → ResidueBox (κ := κ) Q) (X : SampleDomain → weightedSimplex 𝓔 N), Uniform2 (pair2 B' X) →
      |pairing2 ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o => shiftModVector 1 (B' o) (X o)))
        (partitionValue w.A.toEquivariantModel B')| ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
  obtain ⟨C₀, c₀, hF⟩ := ZetaTheory.Filter.CommonSupportRefinement.exists_window_filter_refinement hH 1
  refine ⟨C₀, max c₀ 4, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl logTwoSteps hS 𝓔 hinj radius9 hAbsBound hLogBound Q _ hQ hQAux J B' X hBX
  have hFInst := hF C₀ (max c₀ 4) le_rfl (le_max_left _ _) w sc g hE ε Θ r κ m N ϖ i₀ kl logTwoSteps hS 𝓔 hinj radius9
    hAbsBound hLogBound Q hQ hQAux J B' X hBX
  clear hF
  obtain ⟨hTPowLower, -, hScalarBound⟩ := hE.prime_power_scale_of_bounds
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hTPowLower
  have hFourHundredLeT : (400 : ℝ) ≤ sc.T := le_trans ((by norm_num : (400 : ℝ) ≤ 10 ^ 3).trans
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) hTPowLower
  clear hTPowLower
  have hTPos : (0 : ℝ) < sc.T := lt_of_lt_of_le zero_lt_one hOneLeT
  have hOneLeTheta : (1 : ℝ) ≤ Θ := le_trans (by norm_num) hS.theta_ge_hundred
  have hThetaFourthLeT : Θ ^ 4 ≤ sc.T :=
    le_trans (pow_le_pow_right₀ hOneLeTheta (le_max_right c₀ 4)) hS.baseLe2
  have hcard : (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ 2 * Θ ^ 2 := by
    have hm : ((m : ℝ) + 1) ≤ 2 * Θ := by
      have : (m : ℝ) ≤ r := by exact_mod_cast hS.mLeR
      linarith [hS.r_le]
    have hKappaNonneg : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    nlinarith [hS.kappaLe]
  have hInvTLeLowDigitSum : sc.T⁻¹ ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
    unfold PrimePowerApproximation.lowDigitSum
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hShiftedGramBound : pairing2 ((StructuralData.stack fun α => (J α).toRationalApproximantFamily.toStructuralData).Y (fun o => shiftModVector 1 (B' o) (X o)))
      (partitionValue w.A.toEquivariantModel B') ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
    refine hFInst.trans (le_trans (le_of_eq ?_) hInvTLeLowDigitSum)
    simp
  have hAdd : Uniform2 (fun o => shiftModVector 1 (B' o) (X o)) := hBX.comp shiftModVector_balanced
  have hShiftedColumnsNondeg : ∀ α : CoordIndex2 κ m, Uniform2 (fun o => shiftModVector 1 (B' o) (X o) α) := by
    intro α
    have hs : Function.Surjective (Pi.evalAddMonoidHom (fun α : CoordIndex2 κ m => ZMod (Q α.2)) α) :=
      Function.surjective_eval α
    exact hAdd.comp (uniform_fibers_surjective_add_hom _ hs)
  have hB : Uniform2 B' := hBX.comp (ZeroEstimates.Nondegeneracy.uniform_fibers_fst_of_equiv (Equiv.refl _))
  have hBEntropyLeT : H B' ≤ sc.T := by
    rw [hB.H, Fintype.card_pi]
    simp only [ZMod.card, Nat.cast_prod]
    rw [Real.log_prod (fun α _ => by exact_mod_cast (NeZero.ne (Q α.2)))]
    have h1 : ∀ α : CoordIndex2 κ m, Real.log (Q α.2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) / 2 := fun α =>
      (hQAux α.2).trans (div_le_div_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)) (by norm_num))
    calc ∑ α, Real.log (Q α.2 : ℝ) ≤ ∑ _α : CoordIndex2 κ m, sc.T ^ (1 / 2 : ℝ) / 2 := Finset.sum_le_sum fun α _ => h1 α
      _ = (Fintype.card (CoordIndex2 κ m) : ℝ) * (sc.T ^ (1 / 2 : ℝ) / 2) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (2 * Θ ^ 2) * (sc.T ^ (1 / 2 : ℝ) / 2) := by
        gcongr
      _ ≤ sc.T := by
        have hs : sc.T ^ (1 / 2 : ℝ) * sc.T ^ (1 / 2 : ℝ) = sc.T := by
          rw [← Real.rpow_add hTPos]; norm_num
        have hThetaSqLeSqrtT : Θ ^ 2 ≤ sc.T ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_eq_rpow]
          apply Real.le_sqrt_of_sq_le
          nlinarith
        have hp : 0 ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_nonneg hTPos.le _
        nlinarith
  have hShiftedFamilyResult := w.gram_partition_element_lower_bound J (fun α o => shiftModVector 1 (B' o) (X o) α) hShiftedColumnsNondeg B' hB.1 hBEntropyLeT
  have hCardErrorLeLowDigitSum : 100 * (Fintype.card (CoordIndex2 κ m) : ℝ) * sc.e * sc.T ≤ PrimePowerApproximation.lowDigitSum sc 5 := by
    refine le_trans ?_ hInvTLeLowDigitSum
    have he0 : 0 ≤ sc.e := sc.tPowInvPos.le
    have hETPowLeOne : sc.e * sc.T ^ 20 ≤ 1 := by
      have hNegPowEqInv : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
        rw [Real.rpow_neg hTPos.le]; norm_cast
      have hp : 0 < sc.T ^ 20 := by positivity
      have := mul_le_mul_of_nonneg_right (hScalarBound.trans_eq hNegPowEqInv) hp.le
      rwa [inv_mul_cancel₀ hp.ne'] at this
    have hScaledCubeLeTwentieth : 200 * sc.T ^ 3 ≤ sc.T ^ 20 := by
      have h1 : sc.T ^ 3 * 200 ≤ sc.T ^ 3 * sc.T := by
        have : (0 : ℝ) ≤ sc.T ^ 3 := by positivity
        exact mul_le_mul_of_nonneg_left (by linarith) this
      have h2 : sc.T ^ 4 ≤ sc.T ^ 20 := pow_le_pow_right₀ hOneLeT (by norm_num)
      nlinarith [h1, h2]
    have hThetaSqLeT : Θ ^ 2 ≤ sc.T := le_trans (pow_le_pow_right₀ hOneLeTheta (by norm_num)) hThetaFourthLeT
    have hc : (Fintype.card (CoordIndex2 κ m) : ℝ) ≤ 2 * sc.T := hcard.trans (by linarith)
    have key : 100 * (Fintype.card (CoordIndex2 κ m) : ℝ) * sc.e * sc.T * sc.T ≤ 1 := by
      have hc0 : (0 : ℝ) ≤ Fintype.card (CoordIndex2 κ m) := Nat.cast_nonneg _
      calc 100 * (Fintype.card (CoordIndex2 κ m) : ℝ) * sc.e * sc.T * sc.T
          ≤ 100 * (2 * sc.T) * sc.e * sc.T * sc.T := by gcongr
        _ = sc.e * (200 * sc.T ^ 3) := by ring
        _ ≤ sc.e * sc.T ^ 20 := mul_le_mul_of_nonneg_left hScaledCubeLeTwentieth he0
        _ ≤ 1 := hETPowLeOne
    calc 100 * (Fintype.card (CoordIndex2 κ m) : ℝ) * sc.e * sc.T
        = (100 * (Fintype.card (CoordIndex2 κ m) : ℝ) * sc.e * sc.T * sc.T) * sc.T⁻¹ := by
          field_simp
      _ ≤ 1 * sc.T⁻¹ := mul_le_mul_of_nonneg_right key (inv_nonneg.2 hTPos.le)
      _ = sc.T⁻¹ := one_mul _
  rw [abs_le]
  refine ⟨?_, hShiftedGramBound⟩
  have : -(PrimePowerApproximation.lowDigitSum sc 5) ≤ -(100 * (Fintype.card (CoordIndex2 κ m) : ℝ) * sc.e * sc.T) := neg_le_neg hCardErrorLeLowDigitSum
  exact this.trans hShiftedFamilyResult

end ZetaTheory.Filter.NormAsymptotics
