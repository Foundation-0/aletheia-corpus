/- Reading edition
Combines narrow support and small error estimates to bound a transformed stack norm by the
square root of summed profile self-pairings plus an explicit error.
-/

module

public import P.Zeta.P.PairedWeightTransferStage
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.S.SharedIntervalScaleEnvironment
public import P.Zeta.S.SharedIntervalParameterMonotonicity
public import P.Zeta.T.TransferredIndicatorWeightBounds
public import P.Zeta.S.StageModulusExistence
public import P.Zeta.G.GluedShearTransferAssembly
public import P.Zeta.S.StageJointInputExistence
public import P.Zeta.S.ShearedStackOppositeCellApproximation
public import P.Zeta.S.SaturatedLiftNormBound
public import P.Zeta.S.SplitBoxIndependenceAndNormComparison
public import P.Zeta.S.SaturatedLiftNormIndependence
public import P.Zeta.G.GluedFamilyNormEstimate
public import P.Zeta.N.NondegenerateFiniteExtension
public import P.Zeta.N.NormAndRestrictionBasics
public import P.PrimeCoordinates.P.PairShearRenamingAndReflection

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.WeightedStepFiberCompatibility.StageProfileEstimates

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility

theorem step_profiles_support_narrow {σ : Type} {P : σ → WeightSystem} {m : ℕ} {k₀ k₁ : ℤ} {h η : ℝ} (hh : 0 < h) (hη : 0 < η)
    (hk₀ : 0 ≤ k₀) (hr : Real.exp (k₁ * η) ≤ 1.9) (hP : ∀ α, (P α).withinBounds m k₀ k₁) :
    ∀ α j μ, boundedStepFamily h η P α j μ ≠ 0 → h ≤ μ ∧ μ ≤ 19 / 10 * h := by
  intro α j μ hHyp
  simp only [boundedStepFamily, WeightSystem.toBoundedStep] at hHyp
  split_ifs at hHyp with hμ
  · obtain ⟨hlo, hhi⟩ := (hP α).2.2.2 j _ hHyp
    have hMuDivHPos : 0 < μ / h := div_pos hμ hh
    constructor
    · have h1 : 0 < ⌈Real.log (μ / h) / η⌉ := by omega
      have h2 : 0 < Real.log (μ / h) / η := Int.ceil_pos.1 h1
      have h3 : 0 < Real.log (μ / h) := by
        rw [← div_mul_cancel₀ (Real.log (μ / h)) hη.ne']; exact mul_pos h2 hη
      have h4 : 1 < μ / h := by
        by_contra hc
        push_neg at hc
        have := Real.log_nonpos hMuDivHPos.le hc
        linarith
      exact ((one_lt_div hh).1 h4).le
    · have h1 : ⌈Real.log (μ / h) / η⌉ ≤ k₁ := by omega
      have h2 : Real.log (μ / h) / η ≤ k₁ := Int.ceil_le.1 h1
      have h3 : Real.log (μ / h) ≤ k₁ * η := (div_le_iff₀ hη).1 h2
      have h4 : μ / h ≤ Real.exp (k₁ * η) := (Real.log_le_iff_le_exp hMuDivHPos).1 h3
      norm_num at hr
      have h5 : μ / h ≤ 19 / 10 := by linarith
      exact (div_le_iff₀ hh).1 h5
  · exact absurd rfl hHyp

theorem scaled_moduli_one_apply {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : PairDecomposition Pl Rest σ) (Q : σ → ℕ) (α : σ) : e.scaledModuli 1 Q α = Q α := by
  unfold PairDecomposition.scaledModuli
  split <;> simp

theorem stage_profile_rest_eq {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    (e : PairDecomposition Pl Rest σ) (h η lam : ℝ) (A : ℝ≥0) (f : σ → ℤ → ℕ) (i : Rest) :
    boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) (e (Sum.inr i)) = boundedStepFamily h η (scaledIndicatorWeights A f) (e (Sum.inr i)) := by
  funext j μ
  simp [boundedStepFamily, transferredIndicatorWeights, PairDecomposition.transferPairedWeights, WeightSystem.toBoundedStep]

theorem norm_le_add_of_dist_le {w : ZeroEstimates.Setup2} {x x' : w.A.M.F} {d : ℝ} (h : dist x x' ≤ d) : norm2 x ≤ d + norm2 x' := by
  rw [← PrimePowerApproximation.WideExpansionSupport.dist_zero_eq_norm2 x, ← PrimePowerApproximation.WideExpansionSupport.dist_zero_eq_norm2 x']
  linarith [dist_triangle x x' 0]

theorem two_div_le_o_one {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {t : ℝ} (ht : sc.T ≤ t) : 2 / t ≤ o₁ sc := by
  have hOneLeT5 : (10 : ℝ) ^ 5000 ≤ sc.T := hT.1
  have hFourLeT : (4 : ℝ) ≤ sc.T :=
    le_trans ((by norm_num : (4 : ℝ) ≤ 10).trans (le_self_pow₀ (by norm_num) (by norm_num))) hOneLeT5
  clear hOneLeT5
  have hTPos4 : (0 : ℝ) < sc.T := lt_of_lt_of_le (by norm_num) hFourLeT
  have ho : o₁ sc = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := rfl
  have h2 : (2 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := by
    have : (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
    calc (2 : ℝ) = (4 : ℝ) ^ (1 / 2 : ℝ) := this
      _ ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hFourLeT (by norm_num)
  have h3 : sc.T ^ (1 / 2 : ℝ) ≤ sc.T ^ (1 - (1 / 3 : ℝ) ^ 5) :=
    Real.rpow_le_rpow_of_exponent_le (le_trans (by norm_num) hFourLeT) (by norm_num)
  have h4 : sc.T ^ (1 - (1 / 3 : ℝ) ^ 5) * sc.T⁻¹ = sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add hTPos4]; ring_nf
  have hScalarCondition : 0 < t := lt_of_lt_of_le hTPos4 ht
  rw [ho, ← h4]
  calc 2 / t ≤ 2 / sc.T := div_le_div_of_nonneg_left (by norm_num) hTPos4 ht
    _ = 2 * sc.T⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ sc.T ^ (1 - (1 / 3 : ℝ) ^ 5) * sc.T⁻¹ :=
        mul_le_mul_of_nonneg_right (h2.trans h3) (inv_nonneg.2 hTPos4.le)

theorem low_digit_sum_four_le_o_one {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) : PrimePowerApproximation.lowDigitSum sc 4 ≤ o₁ sc := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  unfold o₁ PrimePowerApproximation.lowDigitSum
  exact Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)

theorem sqrt_mul_low_digit_sum_one_le_o_one {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {M : ℝ} (hM1 : 1 ≤ M) (hM : M ≤ sc.T ^ (1 / 1000 : ℝ)) :
    Real.sqrt M * PrimePowerApproximation.lowDigitSum sc 1 ≤ o₁ sc := by
  have hOneLeT5 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have hTPos4 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT5
  have hS : Real.sqrt M ≤ M :=
    calc Real.sqrt M ≤ Real.sqrt (M ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = M := Real.sqrt_sq (by linarith)
  unfold o₁ PrimePowerApproximation.lowDigitSum
  calc Real.sqrt M * sc.T ^ (-((1 / 3 : ℝ) ^ 1)) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-((1 / 3 : ℝ) ^ 1)) :=
        mul_le_mul_of_nonneg_right (hS.trans hM) (Real.rpow_nonneg hTPos4.le _)
    _ = sc.T ^ ((1 / 1000 : ℝ) + -((1 / 3 : ℝ) ^ 1)) := (Real.rpow_add hTPos4 _ _).symm
    _ ≤ sc.T ^ (-((1 / 3 : ℝ) ^ 5)) := Real.rpow_le_rpow_of_exponent_le hOneLeT5 (by norm_num)

theorem thirty_mul_div_le_o_one {sc : InfiniteDepthScaling} (hT : PrimePowerApproximation.isAdmissible2 sc) {M t : ℝ} (hSizeNonneg3 : 0 ≤ M) (hM : M ≤ sc.T)
    (ht : sc.T ^ 3 ≤ t) : 30 * M / t ≤ o₁ sc := by
  have hT15LeBeta : (15 : ℝ) ≤ sc.T :=
    le_trans ((by norm_num : (15 : ℝ) ≤ 10 ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) hT.1
  have hTPos4 : (0 : ℝ) < sc.T := by linarith
  have hScalarCondition : 0 < t := lt_of_lt_of_le (by positivity) ht
  have h1 : 30 * M / t ≤ 2 / sc.T := by
    rw [div_le_div_iff₀ hScalarCondition hTPos4]
    have h2 : 30 * M * sc.T ≤ 30 * sc.T * sc.T := by nlinarith
    have h3 : 30 * sc.T * sc.T ≤ 2 * sc.T ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_left hT15LeBeta (sq_nonneg sc.T)]
    linarith
  exact h1.trans (two_div_le_o_one hT le_rfl)

theorem stage_transformed_stack_norm_le (hS : ZeroEstimates.BandApproximantExists) : ∃ c : ℕ, ∀ {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl Rest : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    {e : PairDecomposition Pl Rest σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ}
    [∀ α, NeZero (e.scaledModuli a q α)] {k : ℕ} {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {wi : ℤ} {R'' : ℕ}
    (hH : satisfiesStageHypotheses sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    ScaleBounds7 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) → (m : ℝ) ≤ Θ →
    HasUniformWeightApproximations w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc → AdmissibleWeight a ν Hn wi →
    (t : ℝ) * sc.G ^ 5 + 2 ≤ R'' → (R'' : ℝ) ≤ sc.G ^ 7 →
    (∀ α, zc + c * Real.log sc.T ≤ Real.log (q α) ∧ zc + c * Real.log sc.T ≤ Real.log (e.scaledModuli a q α) ∧
      Real.log (q α) ≤ z ∧ Real.log (e.scaledModuli a q α) ≤ z) →
    (Fintype.card σ : ℝ) * z ≤ sc.T ^ (1 / 1000 : ℝ) → lo + 60 * Real.log sc.T + Real.log Hn ≤ U →
    (∀ α, Real.log (q α) + Real.log Hn + 50 * Real.log sc.T ≤ U) →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α) ∧
      ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (e.scaledModuli a q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    1 ≤ Fintype.card σ →
    ∀ (ζ : ∀ α, CellStableFamily w sc (q α) (boundedStepFamily h η (scaledIndicatorWeights A f) α)), (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) →
      ∀ X : SampleDomain → Box (e.scaledModuli a q), Uniform2 X →
        norm2 ((e.transformedShearFamily hH.inj wi t R'' hH.admissibleScale_weightTarget (StructuralData.stack fun α => (ζ α).toStructuralData)).Y X) ≤
          Real.sqrt (∑ α, crossEnergy sc.n (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) α)
            (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) α)) +
          Θ ^ c * (ϖ + Real.sqrt η + o₁ sc) * Real.sqrt (Fintype.card σ : ℝ) := by
  obtain ⟨cW, hW⟩ := ShearedStackApproximation.sheared_stack_approx_opposite_cell hS
  obtain ⟨cB, hB⟩ := SaturatedLiftBound.exists_saturated_lift_norm_bound hS
  obtain ⟨cF, hF⟩ := GluedShearTransfer.exists_glued_transfer_bound
  obtain ⟨cAux, hAux⟩ := StageJointInput.exists_stage_joint_input_bound
  obtain ⟨cS, hProdCompat⟩ := ApproximationBounds2.exists_moduli_for_stage (cW + cB + 4)
  refine ⟨cS + 2 * (cW + cB + 4) + 2 * cF + cAux + 4, ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl Rest _ _ _ _ e f A q _ a _ k ν Hn J ϖ lam t wi R'' hH hE htT hCond
    hSup hP hR1 hSqrtLe12 _ _ _ _ hPowBound9 hLoCubeLe hThetaEq2 hUT hσ1 ζ hζ X hX
  classical
  set C := cS + 2 * (cW + cB + 4) + 2 * cF + cAux + 4 with hC
  letI : Fintype Rest := Fintype.ofInjective (fun i => e (Sum.inr i)) (e.injective.comp Sum.inr_injective)
  haveI : Nonempty σ := Fintype.card_pos_iff.1 (by omega)
  have hScaleOk : PrimePowerApproximation.isAdmissible2 sc := hH.prime_power_scale_of_bounds
  have hT15LeBeta : (15 : ℝ) ≤ sc.T :=
    le_trans ((by norm_num : (15 : ℝ) ≤ 10 ^ 2).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) hScaleOk.1
  have hLogTLower : 5000 * Real.log 10 ≤ Real.log sc.T := by
    have h5 := Real.log_le_log (by positivity) hScaleOk.1
    rw [Real.log_pow] at h5
    push_cast at h5
    exact h5
  have hOneLeT3 : (1 : ℝ) ≤ sc.T := by linarith
  have hTPos4 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos hOneLeT3
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT3
  have hCNeZero : C ≠ 0 := by omega
  have hMulLogTLe : ∀ n : ℕ, n ≤ C → (n : ℝ) * Real.log sc.T ≤ (C : ℝ) * Real.log sc.T :=
    fun n hn => mul_le_mul_of_nonneg_right (by exact_mod_cast hn) hLogTNonneg
  have hTPowLeT : ∀ n : ℕ, n ≤ C → sc.T ^ n ≤ (t : ℝ) := fun n hn => (pow_le_pow_right₀ hOneLeT3 hn).trans htT
  have hScTLeT : sc.T ≤ (t : ℝ) := (le_self_pow₀ hOneLeT3 hCNeZero).trans htT
  have hOneLeT : (1 : ℝ) ≤ t := hOneLeT3.trans hScTLeT
  have hOneLeH2 : (1 : ℝ) ≤ h := le_trans (one_le_pow₀ hOneLeT3) hE.threshold_le_half
  have hOneLeHT : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH2 hOneLeT3
  have hHTLeG : h * sc.T ≤ sc.G := (le_self_pow₀ hOneLeHT hCNeZero).trans hE.scaleCondition
  have hTLeG : sc.T ≤ sc.G := le_trans (le_mul_of_one_le_left hTPos4.le hOneLeH2) hHTLeG
  have hOneLeG : (1 : ℝ) ≤ sc.G := hOneLeT3.trans hTLeG
  have hGNonneg : (0 : ℝ) ≤ sc.G := by linarith
  have hM1 : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast hσ1
  have hCardSigmaLeT : (Fintype.card σ : ℝ) ≤ sc.T := hE.hMLePow.trans
    (by simpa using Real.rpow_le_rpow_of_exponent_le hOneLeT3 (by norm_num : (1 / 1000 : ℝ) ≤ 1))
  have hkPos : 0 < k := by have := hH.kLowerBound; omega
  have hOneLeHn : (1 : ℝ) ≤ Hn := by
    have h1 := hH.nodes ⟨0, hkPos⟩
    have h2 : (1 : ℝ) ≤ (ν ⟨0, hkPos⟩ : ℝ) := by exact_mod_cast h1.1
    linarith [h1.2]
  have hkLeTPow : (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    hH.hKLe11.trans (Real.rpow_le_rpow_of_exponent_le hOneLeT3 (by norm_num))
  obtain ⟨wi', hwiEqFloor⟩ : ∃ wi' : ℤ, wi' = ⌊Hn⌋ := ⟨_, rfl⟩
  have hNuLeWi : ∀ v, ν v ≤ wi' := fun v => by rw [hwiEqFloor]; exact Int.le_floor.2 (hH.nodes v).2
  have hOneLeWiPrime : 1 ≤ wi' := le_trans (hH.nodes ⟨0, hkPos⟩).1 (hNuLeWi _)
  have hWiPrimeLeHn : (wi' : ℝ) ≤ Hn := by rw [hwiEqFloor]; exact Int.floor_le Hn
  obtain ⟨s, hs⟩ : ∃ s : ℤ, s = wi' + 1 := ⟨_, rfl⟩
  have hsLeHnAddOne : (s : ℝ) ≤ Hn + 1 := by rw [hs]; push_cast; linarith
  have hs0 : (0 : ℝ) ≤ s := by
    have : (1 : ℝ) ≤ wi' := by exact_mod_cast hOneLeWiPrime
    rw [hs]; push_cast; linarith
  have hPairValid2 : admissiblePoint ν (s, 1) := ⟨by simp, fun v => by have := hNuLeWi v; show s - ν v * 1 ≠ 0; omega⟩
  have hOneLeFloor : (1 : ℝ) ≤ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := by
    have : (1 : ℕ) ≤ ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ :=
      Nat.le_floor (by rw [Nat.cast_one]; exact Real.one_le_rpow hOneLeT3 (by norm_num))
    exact_mod_cast this
  have hHnLeAddFloor : Hn ≤ Hn + ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := le_add_of_nonneg_right (Nat.cast_nonneg _)
  obtain ⟨g, Q, hQNonneg, hSlash, -, hBalance, hGProp, hCS, hLogTheta, hThetaAux7⟩ :=
    hProdCompat (w := w) hH (hE.mono (by omega)) hSup
      (fun α => by have := (hPowBound9 α).1; have := hMulLogTLe cS (by omega); linarith) hLoCubeLe
      (fun α => by have := hThetaEq2 α; have := hMulLogTLe cS (by omega); linarith) hUT hOneLeHn
  haveI := hQNonneg
  have vanishingWeights : ∀ α, w.VanishingWeights sc (Q α) (boundedStepFamily h η (scaledIndicatorWeights A f) α) := fun α => Classical.choice (hThetaAux7 α)
  have hProductPowLeLambda : ∀ n : ℕ, 2 * n ≤ C → ((t : ℝ) * sc.G * sc.T) ^ n ≤ sc.ω.Λ := fun n hn => by
    have h1 : (t : ℝ) * sc.T ≤ sc.G := (mul_le_mul_of_nonneg_right hH.heightBound7 hTPos4.le).trans hHTLeG
    have h2 : (t : ℝ) * sc.G * sc.T ≤ sc.G ^ 2 :=
      calc (t : ℝ) * sc.G * sc.T = sc.G * ((t : ℝ) * sc.T) := by ring
        _ ≤ sc.G * sc.G := mul_le_mul_of_nonneg_left h1 hGNonneg
        _ = sc.G ^ 2 := by ring
    calc ((t : ℝ) * sc.G * sc.T) ^ n ≤ (sc.G ^ 2) ^ n :=
          pow_le_pow_left₀ (mul_nonneg (mul_nonneg (NNReal.coe_nonneg t) hGNonneg) hTPos4.le) h2 n
      _ = sc.G ^ (2 * n) := by rw [← pow_mul]
      _ ≤ sc.G ^ C := pow_le_pow_right₀ hOneLeG hn
      _ ≤ sc.ω.Λ := hE.lambdaLower2
  have hExNondeg : Uniform2 fun o => e.ex a wi (X o) := nondegenerate_comp_balanced (e.ex_balanced hH.admissibleScale_weightTarget wi) X hX
  have c1 := SplitBoxComparison.transformed_norm_le_comparison_norm (w := w) hH.admissibleScale_weightTarget hH.aPrime_le_add hP.1 hP.2.1 hOneLeHn hH.lowerBound7 hH.pairRatioLowerBound hH.hWidthSq
    hH.hVarpiNonneg hH.inj t R'' (StructuralData.stack fun α => (ζ α).toStructuralData) X hX
  have hPairValid : admissiblePoint ν ((a : ℤ) * wi + 1, (a : ℤ)) := by
    refine ⟨Int.isCoprime_iff_gcd_eq_one.1 ⟨1, -wi, by ring⟩, fun v => ?_⟩
    have h1 := hP.2.2 v
    show (a : ℤ) * wi + 1 - ν v * a ≠ 0
    intro h0
    exact h1 (by linear_combination h0)
  have c2 := PointIndependentNorms.saturated_lift_norm_indep_point hH.inj hPairValid hPairValid2 t R''
    (fun v => e.transformedFamily2 (ν v) (StructuralData.stack fun α => (ζ α).toStructuralData)) (fun o => e.ex a wi (X o)) hExNondeg
  have hControlledApprox : ∀ v, ControlledApprox (e.transformedFamily2 (ν v) (StructuralData.stack fun α => (ζ α).toStructuralData))
      (IsAdmissibleZeta.gradedComponent e (fun α => (vanishingWeights α).toRationalApproximantFamily.toStructuralData) (ν v) q)
      (9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T) := fun v =>
    hW (cW + cB + 4) (by omega) w sc g hBalance hGProp e _ m 0 k₁.toNat 5 q Q _ hCS vanishingWeights ζ hζ
      (by have := (hH.nodes v).1; omega) (hH.nodes v).2 hHnLeAddFloor hH.lowerBound7 hH.pairRatioLowerBound hH.hWidthSq hH.hVarpiNonneg
  have hSaturated2 := StageProfileEstimates.norm_le_add_of_dist_le (TransferCertificate.ControlledApprox.averagedStructuralData hH.inj hPairValid2 hkPos hH.t_pos R'' hControlledApprox _ hExNondeg)
  haveI : Nonempty (Box Q) := ⟨fun _ => 0⟩
  obtain ⟨B', hB'⟩ := ZeroDensityData2.ProfileTranslationEstimates.exists_nondegenerate_pair_extension (Θ := Box Q) (fun o => e.ex a wi (X o)) hExNondeg
  have hBNondeg : Uniform2 (pair2 B' fun o => e.ex a wi (X o)) := ShearSymmetry.nondegenerate_pair_swap hB'
  have hBResult := hB (cW + cB + 4) (by omega) w sc g hBalance hGProp e _ m 0 k₁.toNat 5 q Q _ hCS h (19 / 10 * h)
    (step_profiles_support_narrow (by linarith) hH.etaPos hH.kZeroNonneg hH.ratio hH.ok) le_rfl (by linarith) vanishingWeights ν hH.inj hH.kLowerBound hkLeTPow
    (fun v => by
      have h1 : (1 : ℝ) ≤ ν v := by exact_mod_cast (hH.nodes v).1
      have h2 := (hH.nodes v).2
      rw [abs_le]; constructor <;> linarith)
    t (hTPowLeT _ (by omega)) hH.heightBound7 (by rw [← hH.logBalancedWordCount_eq_sum]; linarith [hH.hScaleBound32]) (hProductPowLeLambda _ (by omega)) R'' hR1 hSqrtLe12
    s hPairValid2 (by rw [abs_le]; constructor <;> linarith) B' _ hBNondeg
  have hOneDvdQ : e.AdmissibleScale 1 Q := ⟨le_rfl, fun _ => one_dvd _⟩
  haveI : ∀ α, NeZero (e.scaledModuli 1 Q α) := fun α => ⟨by rw [scaled_moduli_one_apply]; exact NeZero.ne _⟩
  haveI : Nonempty (Box (e.scaledModuli 1 Q)) := ⟨fun _ => 0⟩
  obtain ⟨V, hV⟩ := ZeroDensityData2.ProfileTranslationEstimates.exists_nondegenerate_pair_extension (Θ := Box (e.scaledModuli 1 Q)) X hX
  have hX' : Uniform2 V := nondegenerate_comp_balanced TransferCertificate.snd_isBalanced (fun o => (X o, V o)) hV
  have J' : ∀ α, w.VanishingWeights sc (e.scaledModuli 1 Q α) (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) α) := fun α =>
    Classical.choice ((hSup _ (transferred_weights_within_bounds hH α)).1 (e.scaledModuli 1 Q α) (by rw [scaled_moduli_one_apply]; exact (hLogTheta α).1)
      (by rw [scaled_moduli_one_apply]; linarith [(hLogTheta α).2.1]))
  have loWeights : ∀ π, w.VanishingWeights sc (Q (e.lo π)) (boundedStepFamily h η (transferredIndicatorWeights e h η lam A f) (e.lo π)) := fun π =>
    Classical.choice ((hSup _ (transferred_weights_within_bounds hH (e.lo π))).1 (Q (e.lo π)) (hLogTheta _).1
      (by linarith [(hLogTheta (e.lo π)).2.1]))
  have hCondAtOne : satisfiesStageHypotheses sc h η m k₀ k₁ e f A q 1 ν Hn J ϖ lam t :=
    { hH with admissibleScale_weightTarget := ⟨le_rfl, fun _ => one_dvd _⟩, aPrime_le_add := by norm_num }
  have hP1 : AdmissibleWeight 1 ν Hn wi' := ⟨by omega, hWiPrimeLeHn, fun v => by have := hNuLeWi v; push_cast; omega⟩
  have hprime := hAux (w := w) hCondAtOne (hE.mono (by omega)) hCond (hTPowLeT cAux (by omega)) hP1
  have hTPowLeBetaPow : sc.T ^ 4 ≤ (g.β * sc.T) ^ (cW + cB + 4) := by
    rw [hSlash]
    exact (pow_le_pow_right₀ hOneLeT3 (by omega)).trans
      (pow_le_pow_left₀ hTPos4.le (le_mul_of_one_le_left hTPos4.le hOneLeH2) _)
  have hQLoLeQUp : ∀ π, Hn * sc.T ^ 4 * (Q (e.lo π) : ℝ) ≤ Q (e.up π) := fun π => by
    have h1 := hCS.piBound π
    have h2 : Hn * sc.T ^ 4 ≤ (Hn + ⌊sc.T ^ (1 / 100 : ℝ)⌋₊) * (g.β * sc.T) ^ (cW + cB + 4) * 1 := by
      rw [mul_one]
      exact mul_le_mul hHnLeAddFloor hTPowLeBetaPow (by positivity) (add_nonneg (by linarith) (Nat.cast_nonneg _))
    exact (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)).trans h1
  have hCardMulLeR : (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4) ≤ R'' := by
    have htLeTG : (t : ℝ) ≤ t * sc.G := le_mul_of_one_le_right (NNReal.coe_nonneg t) hOneLeG
    have hA : (t : ℝ) * (2 * sc.G + 1) + 4 ≤ 7 * t * sc.G := by linarith
    have hSevenLeGCube : (7 : ℝ) ≤ sc.G ^ 3 :=
      ((by norm_num : (7 : ℝ) ≤ 15).trans (hT15LeBeta.trans hTLeG)).trans
        (le_self_pow₀ hOneLeG (by norm_num))
    have hSevenTGLePow : sc.G * (7 * t * sc.G) ≤ t * sc.G ^ 5 := by
      have := mul_le_mul_of_nonneg_left hSevenLeGCube (by positivity : (0 : ℝ) ≤ t * sc.G ^ 2)
      linarith
    calc (Fintype.card σ : ℝ) * ((t : ℝ) * (2 * sc.G + 1) + 4)
        ≤ sc.G * ((t : ℝ) * (2 * sc.G + 1) + 4) := mul_le_mul_of_nonneg_right (hCardSigmaLeT.trans hTLeG)
          (add_nonneg (mul_nonneg (NNReal.coe_nonneg t) (by linarith)) (by norm_num))
      _ ≤ sc.G * (7 * t * sc.G) := mul_le_mul_of_nonneg_left hA hGNonneg
      _ ≤ t * sc.G ^ 5 := hSevenTGLePow
      _ ≤ R'' := by linarith
  have hFResult := hF (w := w) e hOneDvdQ (by norm_num) hScaleOk hE.hMLePow hH.inj hH.kLowerBound hkLeTPow hH.nodes wi' (by omega) hWiPrimeLeHn
    (fun v => by have := hNuLeWi v; push_cast; omega) hH.hLogWidth hQLoLeQUp t (by exact_mod_cast hOneLeT) (hProductPowLeLambda cF (by omega))
    R'' hCardMulLeR (st := boundedStepFamily h η (scaledIndicatorWeights A f)) (st' := boundedStepFamily h η (transferredIndicatorWeights e h η lam A f))
    (stage_profile_rest_eq e h η lam A f) vanishingWeights J' loWeights (Θ * Real.sqrt η / 2) hprime
    (hE.power_bound.trans (inv_anti₀ (pow_pos hTPos4 _) (pow_le_pow_right₀ hOneLeT3 (by omega))))
  have hVProp := hFResult V hX'
  have hPairEq : ((((1 : ℕ) : ℤ) * wi' + 1, ((1 : ℕ) : ℤ)) : ℤ × ℤ) = (s, 1) := by rw [hs]; simp
  rw [hPairEq] at hVProp
  have hDistY : dist ((averagedStructuralData hH.inj (s, 1) t R'' fun v => IsAdmissibleZeta.shearedFamily e (fun α => (vanishingWeights α).toRationalApproximantFamily.toStructuralData) (ν v)).Y
      fun o => e.ex 1 wi' (V o))
      ((PairedProjectionTests.gluedFamily e hOneDvdQ (fun α => (J' α).toRationalApproximantFamily.toStructuralData) (fun π => (loWeights π).toRationalApproximantFamily.toStructuralData)).Y V) ≤
      Real.sqrt (Fintype.card Pl) * (Θ * Real.sqrt η / 2 + o₁ sc + 30 / t) +
        Fintype.card σ * (PrimePowerApproximation.lowDigitSum sc 1 + 30 / t) := hVProp
  have hExVNondeg : Uniform2 fun o => e.ex 1 wi' (V o) := nondegenerate_comp_balanced (e.ex_balanced hOneDvdQ wi') V hX'
  have hAdd : Uniform2 fun o => liftAdd (B' o) (e.ex a wi (X o)) :=
    nondegenerate_comp_balanced IsAdmissibleZeta.shiftAdd_isBalanced (pair2 B' fun o => e.ex a wi (X o)) hBNondeg
  have hTransfer := TransferCertificate.normFromZero_eq_of_nondegenerate
    (averagedStructuralData hH.inj (s, 1) t R'' fun v => IsAdmissibleZeta.shearedFamily e (fun α => (vanishingWeights α).toRationalApproximantFamily.toStructuralData) (ν v)) _ _ hAdd hExVNondeg
  have hSaturated := StageProfileEstimates.norm_le_add_of_dist_le hDistY
  have hVApprox := GluedFamilyNorm.glued_family_norm_le_scale_one e hOneDvdQ hScaleOk hE.hMLePow J' loWeights V hX'
  have hTwoCardPlLe : 2 * (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    have : 2 * Fintype.card Pl ≤ Fintype.card σ := by omega
    exact_mod_cast this
  have hΘ : (17 : ℝ) ≤ Θ := by
    have h2 : Real.log 2 ≤ Real.log 10 := Real.log_le_log (by norm_num) (by norm_num)
    have h3 := Real.log_two_gt_d9
    linarith [hE.log_square_le_of_size]
  have hSizeNonneg3 : (0 : ℝ) ≤ Fintype.card σ := Nat.cast_nonneg _
  have hS0 : 0 ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_nonneg _
  have hS1 : 1 ≤ Real.sqrt (Fintype.card σ : ℝ) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hM1
  have hSqrtCardPlLe : Real.sqrt (2 * Fintype.card Pl) ≤ Real.sqrt (Fintype.card σ : ℝ) := Real.sqrt_le_sqrt hTwoCardPlLe
  have hP' : Real.sqrt (Fintype.card Pl) ≤ Real.sqrt (Fintype.card σ : ℝ) :=
    Real.sqrt_le_sqrt (by linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ Fintype.card Pl)])
  have hOOneNonneg : 0 ≤ o₁ sc := Real.rpow_nonneg hTPos4.le _
  have hSqrtEtaNonneg : 0 ≤ Real.sqrt η := Real.sqrt_nonneg _
  have hScaleSelf := two_div_le_o_one hScaleOk (le_refl sc.T)
  have hScaleTransfer := two_div_le_o_one hScaleOk hScTLeT
  have hScaleBound := low_digit_sum_four_le_o_one hScaleOk
  have hMBound2 := sqrt_mul_low_digit_sum_one_le_o_one hScaleOk hM1 hE.hMLePow
  have hMPowAux := thirty_mul_div_le_o_one hScaleOk hSizeNonneg3 hCardSigmaLeT (hTPowLeT 3 (by omega))
  have hThirtyDivTLeO : 30 / (t : ℝ) ≤ o₁ sc :=
    le_trans (div_le_div_of_nonneg_right (by linarith) (NNReal.coe_nonneg t)) hMPowAux
  have hThetaLePow : Θ ≤ Θ ^ C := le_self_pow₀ (by linarith) hCNeZero
  have f1 := mul_le_mul_of_nonneg_right hSqrtCardPlLe hH.hVarpiNonneg
  have f2 : 20 * Real.sqrt (Fintype.card σ : ℝ) / sc.T ≤ 10 * Real.sqrt (Fintype.card σ : ℝ) * o₁ sc :=
    calc 20 * Real.sqrt (Fintype.card σ : ℝ) / sc.T = 10 * Real.sqrt (Fintype.card σ : ℝ) * (2 / sc.T) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hScaleSelf (by linarith)
  have hPMulLe := mul_le_mul_of_nonneg_right hP'
    (add_nonneg (add_nonneg (div_nonneg (mul_nonneg (by linarith) hSqrtEtaNonneg) (by norm_num)) hOOneNonneg)
      (div_nonneg (by norm_num) (NNReal.coe_nonneg t)) : (0 : ℝ) ≤ Θ * Real.sqrt η / 2 + o₁ sc + 30 / t)
  have hMulSLe := mul_le_mul_of_nonneg_left hThirtyDivTLeO hS0
  have hLowDigitSumLe : (Fintype.card σ : ℝ) * PrimePowerApproximation.lowDigitSum sc 1 ≤ Real.sqrt (Fintype.card σ : ℝ) * o₁ sc :=
    calc (Fintype.card σ : ℝ) * PrimePowerApproximation.lowDigitSum sc 1
        = Real.sqrt (Fintype.card σ : ℝ) * (Real.sqrt (Fintype.card σ : ℝ) * PrimePowerApproximation.lowDigitSum sc 1) := by
          rw [← mul_assoc, Real.mul_self_sqrt hSizeNonneg3]
      _ ≤ _ := mul_le_mul_of_nonneg_left hMBound2 hS0
  have hCardDivTLeO : (Fintype.card σ : ℝ) * (30 / t) ≤ o₁ sc :=
    calc (Fintype.card σ : ℝ) * (30 / t) = 30 * Fintype.card σ / t := by ring
      _ ≤ _ := hMPowAux
  have hOOneLeSqrtMul : o₁ sc ≤ Real.sqrt (Fintype.card σ : ℝ) * o₁ sc := le_mul_of_one_le_left hOOneNonneg hS1
  have g1 := mul_le_mul_of_nonneg_right (show (10 : ℝ) ≤ Θ ^ C by linarith) (mul_nonneg hH.hVarpiNonneg hS0)
  have g2 := mul_le_mul_of_nonneg_right (show Θ / 2 ≤ Θ ^ C by linarith) (mul_nonneg hSqrtEtaNonneg hS0)
  have hThetaPowMulLe := mul_le_mul_of_nonneg_right (show (17 : ℝ) ≤ Θ ^ C by linarith) (mul_nonneg hOOneNonneg hS0)
  linarith

end ZetaTheory.WeightedStepFiberCompatibility.StageProfileEstimates
