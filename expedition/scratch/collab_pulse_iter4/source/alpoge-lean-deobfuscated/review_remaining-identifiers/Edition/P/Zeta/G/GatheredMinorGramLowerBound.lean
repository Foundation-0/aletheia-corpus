/- Reading edition
Assuming band approximant existence, establishes a lower bound on the Gram pairing between
a reflected gathered minor sum and the chain-head consistency row up to one-third of an
inverse power error.
-/

module
public import P.Zeta.G.GluedChainSetupStructure
public import P.ZeroEstimates.A.ApproximationExistenceAndDepthStep
public import P.ZeroEstimates.D.DigitTowerNondegeneracyAndRecurrences
public import P.Zeta.G.GatheredProfileGeometry
public import P.Zeta.R.ReductionGramMonotonicity
public import P.Zeta.G.GatheredSumGramLowerBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZetaTheory.GluedChainBounds.Construction21
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone CompleteCATZeroSpace ZeroEstimates ZeroEstimates.Field ZetaTheory.SmallDigitFold

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem gatheredMinor_gram_lower_bound (hH : Quantitative2.BandApproximantExists L) : ∀ k : ℕ, ∃ c cF : ℕ, ∀ E : ZeroDensityData2 L, E.withinBounds c →
    ∀ (m r : ℕ) (F : ℕ → ZeroDensityData2.DepthProfile L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      E.IsBoundedIncrementSequence m r F → ∀ hExtension6 : ℕ, cF ≤ hExtension6 → ∀ (K : GluedChainSetup E m r F hExtension6) (j : Fin 2),
      totalCrossEnergy m (E.weightLevelSet (F r)) (E.weightLevelSet (F r)) - (E.Z ^ k)⁻¹ / 3 ≤ pairing2 (E.S.reduce2 (gatheredMinorSum E.ℛ K.G K.C.weight3)) (E.restrictedGather (E.weightLevelSet (F r)) (K.G.M 0) (fun ω => coordReduce (E.w.galoisConjugateBasis 1) (K.G.M 0) (K.G.largeRecursionAtLevel 0 ω))) := by
  intro k
  refine ⟨k + 8, 0, ?_⟩
  intro E hE m r F hm hNBound hmn hr hRLeZCube hF hExtension6 _ K j
  have hOneLeT : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.hundred_le_T
  have hTPos : (0 : ℝ) < E.sc.T := by linarith
  have hOneLeZ : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.hundred_le
  have hcR : k + 8 ≤ E.depth6 := hE.1
  have hc1 : 1 ≤ E.depth6 := by omega
  have hTwoLeParam : 2 ≤ E.depth6 := by omega
  have hZT : E.Z ^ (k + 8) ≤ E.sc.T := hE.2.1
  have hZLeT : E.Z ≤ E.sc.T :=
    le_trans (le_self_pow₀ hOneLeZ (by omega)) hZT
  have he : E.sc.e ≤ (E.sc.T ^ (k + 8))⁻¹ :=
    E.width_params_exist.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT hE.1))
  have hn : K.G.n = r := K.n_eq
  have hLengthPos : 0 < K.G.n := by omega
  have hrn : r ≤ K.G.n := hn.ge
  have hLastWeightEq : K.C.weight3 (K.G.n - 0) = E.weightLevelSet (F r) := by
    rw [Nat.sub_zero, K.weightEq K.G.n le_rfl, hn]
  have hLevelSetParams : ShiftChainCondition E.w E.sc E.depth6 E.B m (E.weightLevelSet (F r)) := by
    rw [← K.weightEq r hrn]; exact K.pairModel_property r hrn
  have hInitialModulusAdm : IsAdmissibleExtension E.w E.sc m (K.G.M 0) := (K.adm 0 hLengthPos).2
  have hInitialNondeg : Uniform2 (fun ω => coordReduce (E.w.galoisConjugateBasis 1) (K.G.M 0) (K.G.largeRecursionAtLevel 0 ω)) :=
    ZeroEstimates.Field.ChainGluingData.reduce_level_nondegenerate K.G (Nat.zero_le _)
  set initialGather := E.ℛ.evalOrZero (E.weightLevelSet (F r)) (K.G.M 0) (fun ω => coordReduce (E.w.galoisConjugateBasis 1) (K.G.M 0) (K.G.largeRecursionAtLevel 0 ω)) with hy0
  set f : ℕ → E.w.W.M.F := fun i => E.ℛ.evalOrZero (K.C.weight3 (K.G.n - i)) (K.G.M i)
    (fun o => coordReduce (E.w.galoisConjugateBasis 1) (K.G.M i) (K.G.largeRecursionAtLevel i o)) with hf
  have hGramUpper : pairing2 (gatheredMinorSum E.ℛ K.G K.C.weight3) initialGather ≤
      pairing2 (E.S.reduce2 (gatheredMinorSum E.ℛ K.G K.C.weight3)) (E.restrictedGather (E.weightLevelSet (F r)) (K.G.M 0)
        (fun ω => coordReduce (E.w.galoisConjugateBasis 1) (K.G.M 0) (K.G.largeRecursionAtLevel 0 ω))) := by
    simp only [ZeroDensityData2.restrictedGather]
    exact ZetaTheory.ZeroDensityData2.AdditiveCouplingBounds.gram_le_gram_reduce E.S _ _
  have hSumGramLe : ∑ i ∈ Finset.range K.G.n, pairing2 (f i) initialGather ≤ pairing2 (gatheredMinorSum E.ℛ K.G K.C.weight3) initialGather :=
    ZetaTheory.ZeroDensityData2.GatheredGramBounds.sum_gram_le_gram_box_sum _ _ _
  have hInitialGramLower : totalCrossEnergy m (E.weightLevelSet (F r)) (E.weightLevelSet (F r)) - E.sc.e * E.sc.T ^ 2 ≤ pairing2 (f 0) initialGather := by
    have h := ZetaTheory.RealizationSystem.abs_gram_gather_sub_profile_gram_le E.ℛ hc1 hTwoLeParam hLevelSetParams hLevelSetParams hInitialModulusAdm hInitialNondeg
    have hInitialTermEq : f 0 = initialGather := by simp only [hf, hy0, hLastWeightEq]
    rw [hInitialTermEq]
    linarith [(abs_le.1 h).1]
  have hTailGramLower : ∀ i ∈ Finset.range (K.G.n - 1), -(E.sc.e * E.sc.T ^ 2) ≤ pairing2 (f (i + 1)) initialGather := by
    intro i hi
    have hi' : i + 1 < K.G.n := by have := Finset.mem_range.1 hi; omega
    exact ZetaTheory.RealizationSystem.gram_gather_gather_lower_bound E.ℛ hc1 (K.pairModel_property _ (Nat.sub_le _ _)) hLevelSetParams (K.adm (i + 1) hi').2 hInitialModulusAdm
      (ZeroEstimates.Field.ChainGluingData.reduce_level_nondegenerate K.G hi'.le) hInitialNondeg
  have hsum : totalCrossEnergy m (E.weightLevelSet (F r)) (E.weightLevelSet (F r)) - K.G.n * (E.sc.e * E.sc.T ^ 2) ≤
      ∑ i ∈ Finset.range K.G.n, pairing2 (f i) initialGather := by
    obtain ⟨n', hn'⟩ : ∃ n', K.G.n = n' + 1 := ⟨K.G.n - 1, by omega⟩
    have hfNeZeroAux := hTailGramLower
    rw [hn'] at hfNeZeroAux ⊢
    rw [Finset.sum_range_succ']
    simp only [Nat.add_sub_cancel] at hfNeZeroAux
    have hs := Finset.sum_le_sum hfNeZeroAux
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
    push_cast
    nlinarith [hInitialGramLower]
  set t := E.sc.T with ht
  have hRLeTCube : (r : ℝ) ≤ t ^ 3 := hRLeZCube.trans (pow_le_pow_left₀ (by linarith) hZLeT 3)
  have he0 : 0 ≤ E.sc.e := E.sc.tPowInvPos.le
  have hTotalErrorLe : (K.G.n : ℝ) * (E.sc.e * t ^ 2) ≤ (E.Z ^ k)⁻¹ / 3 := by
    rw [hn]
    have hThreeZPowLe : 3 * E.Z ^ k ≤ t ^ (k + 3) := by
      have h1 : E.Z ^ k ≤ t ^ k := pow_le_pow_left₀ (by linarith) hZLeT k
      have h2 : (3 : ℝ) ≤ t ^ 3 := le_trans (by norm_num) (le_trans E.sc.hundred_le_T (le_self_pow₀ hOneLeT (by norm_num)))
      rw [pow_add]
      nlinarith [mul_le_mul h1 h2 (by norm_num) (by positivity)]
    have hz : 0 < E.Z ^ k := by positivity
    have h3 : (r : ℝ) * (E.sc.e * t ^ 2) ≤ t ^ 3 * ((t ^ (k + 8))⁻¹ * t ^ 2) :=
      mul_le_mul hRLeTCube (mul_le_mul_of_nonneg_right he (by positivity)) (by positivity) (by positivity)
    have h4 : t ^ 3 * ((t ^ (k + 8))⁻¹ * t ^ 2) = (t ^ (k + 3))⁻¹ := by
      rw [show k + 8 = (k + 3) + 5 by ring, pow_add]
      field_simp
    rw [h4] at h3
    refine h3.trans ?_
    rw [inv_le_comm₀ (by positivity) (by positivity), show ((E.Z ^ k)⁻¹ / 3)⁻¹ = 3 * E.Z ^ k by
      field_simp]
    exact hThreeZPowLe
  linarith [hGramUpper, hSumGramLe, hsum, hTotalErrorLe]

end ZetaTheory.GluedChainBounds.Construction21

end
