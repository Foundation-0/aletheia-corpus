/- Reading edition
Proves monotonicity of moduli domination and a comparison between the second and third
digit-sum levels, then derives controlled approximation for profile-based families with
moduli in a suitable range.
-/

module

public import P.Zeta.F.FilterModuliAndGradedFamilies
public import P.Zeta.P.ProjectiveNodeLevels
public import P.Zeta.G.GoodPrimeReductionEstimates
public import P.Zeta.D.DominatedModuliFilterStep
public import P.Zeta.S.StackedFamilyFilteredBounds
public import P.Zeta.S.StackedFamilyParameterEstimates
public import P.Zeta.F.FilterParameterMonotonicity
public import P.Zeta.F.FibreInterpolationSymmetry
public import P.Zeta.B.BinomialConeScalingAndMoment

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Filter

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.ProjectiveLineShells

theorem isModuliDominated_antitone {m : ℕ} {K K' : ℝ} {Q : Fin (m + 1) → ℕ} (h : isModuliDominated K Q) (hK : K' ≤ K) :
    isModuliDominated K' Q := by
  intro i
  refine le_trans ?_ (h i)
  apply Finset.sum_le_sum
  intro l _
  exact mul_le_mul_of_nonneg_left hK (by positivity)

theorem forty_five_mul_level_two_le_three {sc : InfiniteDepthScaling} (hT : (100 : ℝ) ^ 27 ≤ sc.T) : 45 * PrimePowerApproximation.lowDigitSum sc 2 ≤ PrimePowerApproximation.lowDigitSum sc 3 := by
  have hTPos4 : 0 < sc.T := lt_of_lt_of_le (by positivity) hT
  have h1 : ((100 : ℝ) ^ 27) ^ ((2 : ℝ) / 27) = 100 ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have h2 : ((100 : ℝ) ^ 27) ^ ((2 : ℝ) / 27) ≤ sc.T ^ ((2 : ℝ) / 27) :=
    Real.rpow_le_rpow (by positivity) hT (by norm_num)
  have h3 : (42 : ℝ) ≤ sc.T ^ ((2 : ℝ) / 27) := by rw [h1] at h2; linarith
  unfold PrimePowerApproximation.lowDigitSum
  have e2 : -((1 / 3 : ℝ) ^ 3) = -((1 / 3 : ℝ) ^ 2) + 2 / 27 := by norm_num
  rw [e2, Real.rpow_add hTPos4]
  have h4 : 0 ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 2)) := by positivity
  nlinarith

open Classical in
theorem exists_controlled_approx_of_profile : ∃ C c : ℕ, ∀ (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint), ScaleBounds7 c sc g →
    ∀ Θ : ℝ, 100 ≤ Θ → Θ ^ c ≤ sc.T →
    ∀ κ m : ℕ, 1 ≤ m → (m : ℝ) ≤ Θ → (κ : ℝ) ≤ Θ →
    ∀ (ϖ : ℝ≥0) (R : ℕ), sc.T ≤ ϖ → (ϖ : ℝ) ≤ g.β * sc.T → (ϖ : ℝ) * sc.G ^ 2 ≤ R →
      (R : ℝ) ≤ sc.G ^ 4 →
    ∀ (Q : Fin (m + 1) → ℕ) [∀ i, NeZero (Q i)], isModuliDominated ((g.β * sc.T) ^ c) Q →
      (∀ i, Real.log (Q i) ≤ sc.T ^ (1 / 1000 : ℝ) / 2) →
    ∀ (a : ℕ → ℝ → ℝ≥0) (J : ∀ i, w.VanishingWeights sc (Q i) a) (B : SampleDomain → ResidueBox (κ := κ) Q), Uniform2 B →
      sc.ω.ForMostGoodPrimes (1 / 8) fun P => ∀ (h7 : 7 ≤ (P : ℕ)) (E : CoordIndex2 κ m → SampleDomain → ZMod ((P : ℕ) ^ sc.n)),
        Bounds5 sc.τ E (fun α o => ((B o α).val : ℤ)) →
        dist (w.A.restrictValue P ((combineNodes ϖ R fun v => placeModFamily (κ := κ) J v).Y B))
          ((w.core P).shiftIncrement (ϖ⁻¹ • fibreInterp (P : ℕ) (nodeLevels P) (fun x => (ϖ * nodeWeight (nodeOfIndex2 (nodeIndex P x))) •
            coneSum Finset.univ fun k : Fin κ =>
              nodeShellPoint (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a)
                (fun o i => E (k, i) o) (nodeOfIndex2 (nodeIndex P x))) (IntegralProjectivePoint.weightLevelSet P (some 0)))) ≤ PrimePowerApproximation.lowDigitSum sc 3 := by
  obtain ⟨combinedOffset, hA⟩ := DominatedModuliFilter.exists_dominated_moduli_filter
  obtain ⟨relationDegreeBound, hB⟩ := ReductionEstimates.exists_reduction_dist_bound
  obtain ⟨auxiliaryOffset, hC⟩ := FilteredShiftedBounds.exists_filtered_shifted_family
  obtain ⟨compatOffset, hCompatSpec⟩ := StackedFamilies.exists_const_place_family_params
  refine ⟨0, max (max combinedOffset relationDegreeBound) (max (max auxiliaryOffset compatOffset) 30), ?_⟩
  intro w sc g hScaleBound Θ hΘ hThetaPow κ m hm1 hMLeTheta hKappaLe ϖ R hTLeVarpi hVarpiBound hVarpiPos2 hRG Q _ hQBound hLogLt a J B hBAux
  have hCombinedOffsetLeMax : combinedOffset ≤ max (max combinedOffset relationDegreeBound) (max (max auxiliaryOffset compatOffset) 30) := le_trans (le_max_left _ _) (le_max_left _ _)
  have hRelationDegreeLeMax : relationDegreeBound ≤ max (max combinedOffset relationDegreeBound) (max (max auxiliaryOffset compatOffset) 30) := le_trans (le_max_right _ _) (le_max_left _ _)
  have hAuxOffsetLeMax : auxiliaryOffset ≤ max (max combinedOffset relationDegreeBound) (max (max auxiliaryOffset compatOffset) 30) :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  have hCompatOffsetLeMax : compatOffset ≤ max (max combinedOffset relationDegreeBound) (max (max auxiliaryOffset compatOffset) 30) :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have hThirtyLeMax : 30 ≤ max (max combinedOffset relationDegreeBound) (max (max auxiliaryOffset compatOffset) 30) := le_trans (le_max_right _ _) (le_max_right _ _)
  have hT := sc.hundred_le_T
  have hTPos4 : 0 < sc.T := by linarith
  have hOneLeTheta : 1 ≤ Θ := by linarith
  have hThetaPowLeT : ∀ c' ≤ max (max combinedOffset relationDegreeBound) (max (max auxiliaryOffset compatOffset) 30), Θ ^ c' ≤ sc.T := fun c' h =>
    (pow_le_pow_right₀ hOneLeTheta h).trans hThetaPow
  have hβ : sc.T ^ (max (max combinedOffset relationDegreeBound) (max (max auxiliaryOffset compatOffset) 30)) ≤ g.β := hScaleBound.width_params_exist.2.2.2.1
  have hOneLeBetaMulT : 1 ≤ g.β * sc.T := by
    have h1 : 1 ≤ sc.T ^ (max (max combinedOffset relationDegreeBound) (max (max auxiliaryOffset compatOffset) 30)) := one_le_pow₀ (by linarith)
    nlinarith
  have hPowProperty : ∀ c' ≤ max (max combinedOffset relationDegreeBound) (max (max auxiliaryOffset compatOffset) 30), isModuliDominated ((g.β * sc.T) ^ c') Q := fun c' h =>
    isModuliDominated_antitone hQBound (pow_le_pow_right₀ hOneLeBetaMulT h)
  have hCombinedEstimate := hA w sc g (hScaleBound.mono hCombinedOffsetLeMax) Θ hΘ (hThetaPowLeT combinedOffset hCombinedOffsetLeMax) κ m hm1 hMLeTheta hKappaLe Q (hPowProperty combinedOffset hCombinedOffsetLeMax) hLogLt a J B hBAux
  have hLowDigitSumNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 2 := by unfold PrimePowerApproximation.lowDigitSum; positivity
  have hLowDigitSumLeOne : PrimePowerApproximation.lowDigitSum sc 2 ≤ 1 := by
    unfold PrimePowerApproximation.lowDigitSum
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have hRelationEstimate := hB w sc g (hScaleBound.mono hRelationDegreeLeMax) ϖ R hTLeVarpi hVarpiBound hVarpiPos2 hRG
    (fun i => StructuralData.smul (nodeWeight (nodeChoices i)) (placeModFamily (κ := κ) J (nodeChoices i))) hLowDigitSumNonneg hLowDigitSumLeOne
    (fun i => hC w sc g (hScaleBound.mono hAuxOffsetLeMax) Θ hΘ (hThetaPowLeT auxiliaryOffset hAuxOffsetLeMax) κ m hm1 hMLeTheta hKappaLe ϖ R hTLeVarpi hVarpiPos2 Q a J (nodeChoices i))
    (fun i => hCompatSpec w sc g (hScaleBound.mono hCompatOffsetLeMax) Θ hΘ (hThetaPowLeT compatOffset hCompatOffsetLeMax) κ m hm1 hMLeTheta hKappaLe ϖ R hTLeVarpi hVarpiBound hVarpiPos2 hRG Q
      (hPowProperty compatOffset hCompatOffsetLeMax) hLogLt a J (nodeChoices i)) le_rfl B hBAux
  have hHundredPowLeT : (100 : ℝ) ^ 27 ≤ sc.T :=
    le_trans (pow_le_pow_left₀ (by norm_num) hΘ 27) (hThetaPowLeT 27 (by omega))
  refine PrimeWeights2.ForMostGoodPrimes.mono _ (PrimeWeights2.ForMostGoodPrimes.conj2 _ hCombinedEstimate hRelationEstimate) (by norm_num) fun P _ hP => ?_
  obtain ⟨hL, hC'⟩ := hP
  intro h7 E hE
  have hP2 : (P : ℕ) ≠ 2 := by omega
  have hCastNeZero : ∀ k : ℕ, 0 < k → k < (P : ℕ) → ((k : ℕ) : (ZMod (P : ℕ))) ≠ 0 := fun k hk hKLtP h => by
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hk h) (by omega)
  have hOneNeZero : (1 : (ZMod (P : ℕ))) ≠ 0 := by exact_mod_cast hCastNeZero 1 (by norm_num) (by omega)
  have hTwoNeZero : (2 : (ZMod (P : ℕ))) ≠ 0 := by exact_mod_cast hCastNeZero 2 (by norm_num) (by omega)
  have h21 : (2 : (ZMod (P : ℕ))) ≠ 1 := fun h => hOneNeZero (by linear_combination h)
  have hNegTwoNeNegOne : (-2 : (ZMod (P : ℕ))) ≠ -1 := fun h => hOneNeZero (by linear_combination -h)
  let nodeSum : IntegralProjectivePoint → (w.core P).W'.M.F := fun v => coneSum Finset.univ fun k : Fin κ =>
    nodeShellPoint (w.sys P h7) sc.n (fun i : Fin (m + 1) => ((m : ℕ) - (i : ℕ)) • a) (fun o i => E (k, i) o) v
  let y : Fin 3 → (w.core P).W'.M.F := fun i => nodeWeight (nodeChoices i) • nodeSum (nodeChoices i)
  let scaledNodeValue : (OnePoint (ZMod (P : ℕ))) → (w.core P).W'.M.F := fun x => (ϖ * nodeWeight (nodeOfIndex2 (nodeIndex (P : ℕ) x))) • nodeSum (nodeOfIndex2 (nodeIndex (P : ℕ) x))
  let z' : (OnePoint (ZMod (P : ℕ))) → (w.core P).W'.M.F := fun u =>
    if u = ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) then ϖ • y 0 else if u = ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) then ϖ • y 1 else ϖ • y 2
  have hbase : ∀ i : Fin 3, nodeChoices i = nodeOfIndex2 (![2, 1, 0] i) := by
    intro i
    fin_cases i <;> rfl
  have hNodeWeightLeFour : ∀ v : IntegralProjectivePoint, (nodeWeight v : ℝ) ≤ 4 := by
    intro v
    cases v <;> norm_num [nodeWeight]
  have hy0 : ∀ i, (y i).mean2 = 0 := by
    intro i
    show (nodeWeight (nodeChoices i) • nodeSum (nodeChoices i)).mean2 = 0
    rw [Filtration2.degree_smul, hbase i,
      show (nodeSum (nodeOfIndex2 (![2, 1, 0] i))).mean2 = 0 from (hL h7 E hE (![2, 1, 0] i)).2, mul_zero]
  have hZAtZero : z' ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = ϖ • y 0 := by simp [z']
  have hZAtOne : z' ((1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = ϖ • y 1 := by simp [z', hOneNeZero]
  have hz2 : z' ((2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = ϖ • y 2 := by simp [z', hTwoNeZero, h21]
  have hc := hC' h7 y z' hy0 hZAtZero hZAtOne hz2
  have hIndexNegOneEqZero : nodeIndex (P : ℕ) ((-1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = 0 := by simp [nodeIndex, nodeOfIndex2, IntegralProjectivePoint.weightLevelSet]
  have hIndexNegTwoEqOne : nodeIndex (P : ℕ) ((-2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) = 1 := by simp [nodeIndex, nodeOfIndex2, IntegralProjectivePoint.weightLevelSet, hNegTwoNeNegOne]
  have hInfty : nodeIndex (P : ℕ) OnePoint.infty = 2 := by simp [nodeIndex, nodeOfIndex2, IntegralProjectivePoint.weightLevelSet]
  have hPointEstimate := ZetaTheory.GradedFlag.fibreInterp_node_relabel (P : ℕ) hP2 scaledNodeValue z'
    (by rw [hz2]; simp only [scaledNodeValue, hIndexNegOneEqZero, y, mul_smul]; rfl)
    (by rw [hZAtOne]; simp only [scaledNodeValue, hIndexNegTwoEqOne, y, mul_smul]; rfl)
    (by rw [hZAtZero]; simp only [scaledNodeValue, hInfty, y, mul_smul]; rfl)
  have hExceptionalSetEq : nodeLevels (P : ℕ) = {((-1 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))), ((-2 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))), OnePoint.infty} := by
    ext x
    simp only [nodeLevels, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨v, rfl⟩
      fin_cases v <;> simp [nodeOfIndex2, IntegralProjectivePoint.weightLevelSet]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by simp [nodeOfIndex2, IntegralProjectivePoint.weightLevelSet]⟩
      · exact ⟨1, by simp [nodeOfIndex2, IntegralProjectivePoint.weightLevelSet]⟩
      · exact ⟨2, by simp [nodeOfIndex2, IntegralProjectivePoint.weightLevelSet]⟩
  have hLevelZero : IntegralProjectivePoint.weightLevelSet (P : ℕ) (some 0) = ((0 : (ZMod (P : ℕ))) : (OnePoint (ZMod (P : ℕ)))) := by simp [IntegralProjectivePoint.weightLevelSet]
  have hVarpiNeZero : (ϖ : ℝ≥0) ≠ 0 := by
    intro h
    have : (ϖ : ℝ) = 0 := by rw [h]; rfl
    linarith
  have hinv : ϖ⁻¹ = (3 : ℝ≥0) * (3 * ϖ)⁻¹ := by
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
  show dist (w.A.restrictValue P ((3 : ℝ≥0) • (TransferCertificate.averagedStructuralData three_injective (1, 0) ϖ R
      fun i => StructuralData.smul (nodeWeight (nodeChoices i)) (placeModFamily (κ := κ) J (nodeChoices i))).Y B))
    ((w.core P).shiftIncrement (ϖ⁻¹ • fibreInterp (P : ℕ) (nodeLevels (P : ℕ)) scaledNodeValue (IntegralProjectivePoint.weightLevelSet (P : ℕ) (some 0)))) ≤ PrimePowerApproximation.lowDigitSum sc 3
  rw [hExceptionalSetEq, hLevelZero, ← hPointEstimate, hinv, mul_smul, Core.pushforward_smul, ArithmeticModel.reduce_smul, ZetaTheory.GridApproximation.RenamingEquivariance.dist_smul_smul3]
  have hDistBound : ∀ i : Fin 3, dist (w.A.restrictValue P ((StructuralData.smul (nodeWeight (nodeChoices i)) (placeModFamily (κ := κ) J (nodeChoices i))).Y B))
      ((w.core P).shiftIncrement (y i)) ≤ 4 * PrimePowerApproximation.lowDigitSum sc 2 := by
    intro i
    show dist (w.A.restrictValue P (nodeWeight (nodeChoices i) • (placeModFamily (κ := κ) J (nodeChoices i)).Y B))
      ((w.core P).shiftIncrement (nodeWeight (nodeChoices i) • nodeSum (nodeChoices i))) ≤ 4 * PrimePowerApproximation.lowDigitSum sc 2
    rw [ArithmeticModel.reduce_smul, Core.pushforward_smul, ZetaTheory.GridApproximation.RenamingEquivariance.dist_smul_smul3, hbase i]
    have h := (hL h7 E hE (![2, 1, 0] i)).1
    exact mul_le_mul (hNodeWeightLeFour _) h dist_nonneg (by norm_num)
  rw [Fin.sum_univ_three] at hc
  have hPointEq2 := forty_five_mul_level_two_le_three hHundredPowLeT
  have hPointEqZero := hDistBound 0
  have hPointEqOne := hDistBound 1
  have hPointEqTwo := hDistBound 2
  push_cast
  linarith

end ZetaTheory.Filter
