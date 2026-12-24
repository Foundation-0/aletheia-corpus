/- Reading edition
Under the band-approximant and main approximation hypotheses, produces good families whose
stack approximates the normalized band family with error proportional to √(card) times Cε,
Cr²o and Θ^(−A).
-/

module

public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.M.MainApproximationStatement
public import P.Zeta.T.ThreeNodeStackApproximation
public import P.Zeta.W.WeightedStackComparisonBounds
public import P.Zeta.T.TopScaleProfileExistence
public import P.Zeta.R.RegularApproximantExists
public import P.Zeta.R.RegularFamilyUniqueness
public import P.Zeta.C.ChartFiberAverageEstimates
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.P.PushedFamilyProperties
public import P.Zeta.R.ReweightAlgebra
public import P.ZeroEstimates.S.ScalingParameterInequalities
public import P.Zeta.W.WeightedStackApproximationBounds

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.LiftedFamilyEntropy

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.BlockIndex3.ReweightAlgebra

open Classical

set_option maxHeartbeats 800000 in
theorem exists_good_family_stack_approx (hH : BandApproximantExists) (hT : ZetaTheory.BlockIndex3.MainApproximation) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ C₀ : ℝ, ∀ C : ℝ, C₀ ≤ C →
    ∀ A : ℝ, ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (m r : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
      (g : σ₀ → ℤ → ℕ) (q q' : ℕ) [NeZero q] [NeZero q'] (modulus5 : ℕ) (D R o ε U δ : ℝ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → BandScaleBounds c Θ sc h η (Fintype.card (σ₀ × Fin (r + 1))) → 1 ≤ r → r ≤ m →
    (m : ℝ) ≤ sc.n → HasBandSupport η m g → 0 < η → η ≤ 1 / 10000 → (q' : ℝ) * 3 ^ r * (r + 1) * sc.T ^ 10 ≤ q → Real.log q ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ q' →
    C * r ^ 2 * (R + Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) * Real.log q) * Real.log sc.T) * (2 / 5 * h) ≤ modulus5 →
    (modulus5 : ℝ) ≤ 2 / 5 * h * Θ ^ C →
    0 ≤ ε → ε ≤ 1 → 0 ≤ D → D ≤ h * sc.T → 1 ≤ R → Nonempty σ₀ → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U → U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    ∀ S : BandExpansionData w sc h η σ₀ g q D R o ε (3 * sc.n * Real.log sc.Y) U δ,
      ∃ ζ : ∀ α : σ₀ × Fin (r + 1), CellStableFamily w sc q' ((weightedBandProfile r (g α.1) α.2).toBoundedStep h η),
        (∀ α, PrimePowerApproximation.CellApproximationBounds (ζ α)) ∧
        ControlledApprox (normalizedBandFamily r S.st.y q' (Real.toNNReal (2 / 5 * h)) modulus5) (StructuralData.stack fun α => (ζ α).toStructuralData)
          ((C * ε + C * r ^ 2 * o + Θ ^ (-A)) * Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)))) := by
  obtain ⟨cI3, hI⟩ := ThreeNodeApproximation.exists_three_node_stack_approx hH hT
  obtain ⟨ceF, hF⟩ := HalfThresholdStage.TopScaleProfileExistence.topScale_profile_existence hH
  obtain ⟨C₄, hC4, hK⟩ := BandUpperComparison.exists_uniform_graded_flag_bound
  refine ⟨max (max cI3 ceF) 20, fun ce hce => ?_⟩
  have hTwentyLeCe : 20 ≤ ce := by omega
  obtain ⟨cF, hF⟩ := hF ce (by omega)
  refine ⟨2 * C₄, fun C hC A => ?_⟩
  obtain ⟨cI, hI⟩ := hI ce (by omega) (A + 1)
  obtain ⟨cK, hK⟩ := hK C (by linarith) ce
  refine ⟨max (max cI cF) (max cK (⌈C⌉₊ + ⌈2 * |A|⌉₊ + 6000)), fun c hc => ?_⟩
  have hcI : cI ≤ c := by omega
  have hcF : cF ≤ c := by omega
  have hcK : cK ≤ c := by omega
  have hCeilSumLeC : ⌈C⌉₊ + ⌈2 * |A|⌉₊ + 6000 ≤ c := by omega
  intro Θ B x w sc h η m r σ₀ _ _ g q q' _ _ modulus5 D R o ε U δ hS hSt hr1 hrm hmn hSize hEta hEtaLe hQScale hlq hq'
    hEncodedGe hEncodedLe2 hε0 hkAux4 hD0 hD1 hR1 hNonzero hONonneg hOBound4 hδ hUnitNondegenerate hScaledSum4 S
  have hCLeSmallC : C ≤ c := by
    have h1 : C ≤ ⌈C⌉₊ := Nat.le_ceil C
    have h2 : ((⌈C⌉₊ : ℕ) : ℝ) ≤ c := by exact_mod_cast (show ⌈C⌉₊ ≤ c by omega)
    linarith
  have hTwoAAddTwoLeC : 2 * A + 2 ≤ c := by
    have h1 : 2 * |A| ≤ ⌈2 * |A|⌉₊ := Nat.le_ceil _
    have h2 : ((⌈2 * |A|⌉₊ : ℕ) : ℝ) + 6000 ≤ c := by
      exact_mod_cast (show ⌈2 * |A|⌉₊ + 6000 ≤ c by omega)
    have h3 : A ≤ |A| := le_abs_self A
    linarith
  have hHundredLeT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTPos : 0 < sc.T := by linarith
  have hOneLeT : 1 ≤ sc.T := by linarith
  have hHundredLeTheta : (100 : ℝ) ≤ Θ := hSt.ge
  have hThetaPos : 0 < Θ := by linarith
  have hOneLeTheta : 1 ≤ Θ := by linarith
  have hThetaPowLeT : ∀ y : ℝ, y ≤ c → Θ ^ y ≤ sc.T := fun y hy =>
    (Real.rpow_le_rpow_of_exponent_le hOneLeTheta hy).trans (by rw [Real.rpow_natCast]; exact hSt.pow_le)
  have hS2 : Θ ^ (3 : ℕ) ≤ sc.T ^ (1 / 2000 : ℝ) := by
    have h1 : Θ ^ ((c : ℝ) * (1 / 2000)) ≤ sc.T ^ (1 / 2000 : ℝ) := by
      rw [Real.rpow_mul hThetaPos.le, Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) hSt.pow_le (by norm_num)
    have h2 : (6000 : ℝ) ≤ c := by exact_mod_cast (show 6000 ≤ c by omega)
    calc Θ ^ (3 : ℕ) = Θ ^ (3 : ℝ) := by rw [← Real.rpow_natCast]; norm_num
      _ ≤ Θ ^ ((c : ℝ) * (1 / 2000)) := Real.rpow_le_rpow_of_exponent_le hOneLeTheta (by linarith)
      _ ≤ _ := h1
  have hL : sc.T ^ (1 / 1000 : ℝ) = (sc.T ^ (1 / 2000 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    norm_num
  generalize hTPowEq : sc.T ^ (1 / 2000 : ℝ) = normSq6 at hS2 hL
  have hTenPowLe : (10 : ℝ) ^ 6 ≤ Θ ^ 3 := by
    calc (10 : ℝ) ^ 6 = 100 ^ 3 := by norm_num
      _ ≤ Θ ^ 3 := pow_le_pow_left₀ (by norm_num) hHundredLeTheta 3
  have hMillionLeScale : (10 : ℝ) ^ 6 ≤ normSq6 := hTenPowLe.trans hS2
  have hThetaLeScale : Θ ≤ normSq6 := (le_self_pow₀ hOneLeTheta (by norm_num)).trans hS2
  have hMillionMulMaxLeSq : (10 : ℝ) ^ 6 * normSq6 ≤ normSq6 ^ 2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hMillionLeScale (by linarith)
  have hTwoThetaLeTPow : 2 * Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hL]
    linarith
  have hTRootLeT : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hThetaLeTPow : Θ ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hScaleOk : PrimePowerApproximation.isAdmissible2 sc := by
    refine ⟨?_, ?_, ?_⟩
    · calc (10 : ℝ) ^ 5000 = 100 ^ 2500 := by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]
        _ ≤ 100 ^ c := pow_le_pow_right₀ (by norm_num) (by omega)
        _ ≤ Θ ^ c := pow_le_pow_left₀ (by norm_num) hHundredLeTheta c
        _ ≤ sc.T := hSt.pow_le
    · linarith [hSt.hSymm]
    · rw [hS.eEq, Real.rpow_neg hTPos.le, show (20 : ℝ) = ((20 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT hTwentyLeCe)

  have hTSqLeTPow : sc.T ^ 2 ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT (by omega)
  have hHPos : 0 < h := lt_of_lt_of_le (by positivity) (hTSqLeTPow.trans hS.hPowLeH)
  have hHundredTLeSq : 100 * sc.T ≤ sc.T ^ 2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hHundredLeT hTPos.le
  have hHundredTLeH : 100 * sc.T ≤ h := by linarith [hS.hPowLeH]
  have hϖ : ((Real.toNNReal (2 / 5 * h) : ℝ≥0) : ℝ) = 2 / 5 * h := Real.coe_toNNReal _ (by positivity)
  have hScaledHPos : 0 < Real.toNNReal (2 / 5 * h) := Real.toNNReal_pos.mpr (by positivity)
  have hOneLeHT : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le (by linarith) hOneLeT
  have hOneLeLo : 1 ≤ sc.lo := le_trans (one_le_pow₀ hOneLeHT) hS.lamLower
  have hOneLeY : 1 ≤ sc.Y := hOneLeLo.trans sc.lo_le_Y
  have hYPowMulLeQPrime : sc.Y ^ sc.n * (h * sc.T) ^ c ≤ q' :=
    le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hOneLeY (by omega)) (by positivity)) hq'
  have hOneLeQAux : (1 : ℝ) ≤ q' := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q')
  have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hQPrimeLeQ : (q' : ℝ) ≤ q := by
    have h1 : (1 : ℝ) ≤ 3 ^ r * (r + 1) * sc.T ^ 10 := by
      have h3 : (1 : ℝ) ≤ 3 ^ r := one_le_pow₀ (by norm_num)
      have h4 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
      exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h3 h4) (one_le_pow₀ hOneLeT)
    calc (q' : ℝ) = q' * 1 := by ring
      _ ≤ q' * (3 ^ r * (r + 1) * sc.T ^ 10) := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = q' * 3 ^ r * (r + 1) * sc.T ^ 10 := by ring
      _ ≤ q := hQScale
  have hLogQPrimeLeLogQ : Real.log q' ≤ Real.log q := Real.log_le_log (by linarith) hQPrimeLeQ
  have hLogQLeSmallPow : Real.log q ≤ sc.T ^ (1 / 1000 : ℝ) := hlq.trans hThetaLeTPow
  have hLogQPrimeLeSmallPow : Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := hLogQPrimeLeLogQ.trans hLogQLeSmallPow
  have hLogSmallQSum : Real.log q + Real.log q' ≤ sc.T ^ (1 / 1000 : ℝ) := by linarith
  have hLogQLeT : Real.log q ≤ sc.T := hLogQLeSmallPow.trans hTRootLeT
  have hLogQPrimeLeT : Real.log q' ≤ sc.T := hLogQPrimeLeSmallPow.trans hTRootLeT
  obtain ⟨Q, hQDef⟩ : ∃ Q : ℕ, Q = q * ⌈sc.T⌉₊ ^ 10 := ⟨_, rfl⟩
  have hCeilTPos : 0 < ⌈sc.T⌉₊ := Nat.ceil_pos.mpr hTPos
  haveI : NeZero Q := ⟨by rw [hQDef]; exact mul_ne_zero (NeZero.ne q) (pow_ne_zero _ hCeilTPos.ne')⟩
  have hc0 : (0 : ℝ) < ⌈sc.T⌉₊ := by exact_mod_cast hCeilTPos
  have hCastQEq : (Q : ℝ) = q * (⌈sc.T⌉₊ : ℝ) ^ 10 := by rw [hQDef]; push_cast; ring
  have hTLeCeil : sc.T ≤ (⌈sc.T⌉₊ : ℝ) := Nat.le_ceil _
  have hCeilTLeTwoT : (⌈sc.T⌉₊ : ℝ) ≤ 2 * sc.T := by
    have := Nat.ceil_lt_add_one hTPos.le
    linarith
  have hQ : (q : ℝ) * sc.T ^ 10 ≤ Q := by
    rw [hCastQEq]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hTPos.le hTLeCeil 10) (by linarith)
  have hQPrimeLeBigQ : (q' : ℝ) ≤ Q := by
    have : (q : ℝ) ≤ q * sc.T ^ 10 := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hOneLeT)
    linarith
  have hTwoTLeTSq : 2 * sc.T ≤ sc.T ^ 2 := by linarith
  have hLogCeilTBound : Real.log (⌈sc.T⌉₊ : ℝ) ≤ 4000 * normSq6 := by
    have h1 := Real.log_le_rpow_div hc0.le (by norm_num : (0 : ℝ) < 1 / 4000)
    have h2 : (⌈sc.T⌉₊ : ℝ) ^ (1 / 4000 : ℝ) ≤ (sc.T ^ 2) ^ (1 / 4000 : ℝ) :=
      Real.rpow_le_rpow hc0.le (by linarith) (by norm_num)
    have h3 : (sc.T ^ 2) ^ (1 / 4000 : ℝ) = normSq6 := by
      rw [← hTPowEq, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
      norm_num
    rw [h3] at h2
    have h4 : (⌈sc.T⌉₊ : ℝ) ^ (1 / 4000 : ℝ) / (1 / 4000) = 4000 * (⌈sc.T⌉₊ : ℝ) ^ (1 / 4000 : ℝ) := by ring
    linarith
  have hLogBigQLeSmallPow : Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) := by
    rw [hCastQEq, Real.log_mul (by positivity) (by positivity), Real.log_pow, hL]
    push_cast
    linarith [hMillionMulMaxLeSq, hlq, hThetaLeScale, hLogCeilTBound, hMillionLeScale]
  have hLogBigQLeT : Real.log Q ≤ sc.T := hLogBigQLeSmallPow.trans hTRootLeT
  have hHundredLeG : 100 ≤ sc.G := by linarith [sc.threshold_le_half]
  have hHLeG : h ≤ sc.G := by
    have h1 : h ≤ h * sc.T := le_mul_of_one_le_right hHPos.le hOneLeT
    have h2 : h * sc.T ≤ (h * sc.T) ^ c := le_self_pow₀ hOneLeHT (by omega)
    linarith [hS.scaleCondition]
  obtain ⟨R₀, hRZeroEq⟩ : ∃ R₀ : ℕ, R₀ = ⌈2 / 5 * h * sc.G ^ 2⌉₊ := ⟨_, rfl⟩
  have hScaledHGSqLeR : 2 / 5 * h * sc.G ^ 2 ≤ R₀ := by rw [hRZeroEq]; exact Nat.le_ceil _
  have hRLeGFourth : (R₀ : ℝ) ≤ sc.G ^ 4 := by
    have h1 : (R₀ : ℝ) < 2 / 5 * h * sc.G ^ 2 + 1 := by
      rw [hRZeroEq]
      exact Nat.ceil_lt_add_one (by positivity)
    have h2 : h * sc.G ^ 2 ≤ sc.G ^ 3 := by
      calc h * sc.G ^ 2 ≤ sc.G * sc.G ^ 2 := mul_le_mul_of_nonneg_right hHLeG (sq_nonneg _)
        _ = sc.G ^ 3 := by ring
    have h3 : (1 : ℝ) ≤ sc.G ^ 3 := one_le_pow₀ (by linarith)
    have h4 : 2 * sc.G ^ 3 ≤ sc.G ^ 4 := by
      calc 2 * sc.G ^ 3 ≤ sc.G * sc.G ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = sc.G ^ 4 := by ring
    linarith
  have hOneLeCardSigma : 1 ≤ Fintype.card σ₀ := Fintype.card_pos_iff.mpr hNonzero
  have hEncodedBoundLeCardMulR : modulus5 ≤ Fintype.card σ₀ * R₀ := by
    have h1 : Θ ^ C ≤ sc.G ^ 2 := by
      have h4 := hThetaPowLeT C hCLeSmallC
      have h5 : sc.G ≤ sc.G ^ 2 := le_self_pow₀ (by linarith) (by norm_num)
      linarith [sc.threshold_le_half]
    have h2 : (modulus5 : ℝ) ≤ R₀ := by
      calc (modulus5 : ℝ) ≤ 2 / 5 * h * Θ ^ C := hEncodedLe2
        _ ≤ 2 / 5 * h * sc.G ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ R₀ := hScaledHGSqLeR
    have h3 : modulus5 ≤ R₀ := by exact_mod_cast h2
    exact h3.trans (Nat.le_mul_of_pos_left R₀ hOneLeCardSigma)
  have hFamilyWithin : ∀ a, (WeightSystem.indicatorBelow (g a)).withinBounds m 0 (topScaleIndex η) := fun a =>
    WeightedStackEstimates.within_bounds_of_exp_support2 hEta (fun k => hSize.1 a k) (fun k => hSize.2 a k)
  have hComponentCondition : ∀ α : σ₀ × Fin (r + 1), (weightedBandProfile r (g α.1) α.2).withinBounds m 0 (topScaleIndex η) := fun α =>
    WeightedStackEstimates.layer_profile_within_bounds hEta hr1 (fun k => hSize.1 α.1 k) (fun k => hSize.2 α.1 k) α.2
  have hFc := hF c hcF Θ B x w sc h η (Fintype.card (σ₀ × Fin (r + 1))) m q' hS hSt hmn hYPowMulLeQPrime
  have J : ∀ a, w.VanishingWeights sc q ((WeightSystem.indicatorBelow (g a)).toBoundedStep h η) := fun a =>
    Classical.choice ((hFc _ (hFamilyWithin a)).2 q hQPrimeLeQ hLogQLeT)
  have hEachApproximation : ∀ a, w.VanishingWeights sc Q ((WeightSystem.indicatorBelow (g a)).toBoundedStep h η) := fun a =>
    Classical.choice ((hFc _ (hFamilyWithin a)).2 Q hQPrimeLeBigQ hLogBigQLeT)
  have J₀ : ∀ α : σ₀ × Fin (r + 1), w.VanishingWeights sc q' ((weightedBandProfile r (g α.1) α.2).toBoundedStep h η) := fun α =>
    Classical.choice ((hFc _ (hComponentCondition α)).2 q' le_rfl hLogQPrimeLeT)
  have hJBound := WeightedStackEstimates.controlledApprox_stack_of_localProduct S.st hScaleOk hLogQLeSmallPow hQ hLogBigQLeSmallPow hEachApproximation J
  obtain ⟨errorBound, heI⟩ : ∃ e : ℝ, e = ε * Real.sqrt (Fintype.card σ₀) + 2 / sc.T * Real.sqrt (Fintype.card σ₀) :=
    ⟨_, rfl⟩
  rw [← heI] at hJBound
  have hRowNonneg : 0 ≤ errorBound := by
    rw [heI]
    exact add_nonneg (mul_nonneg hε0 (Real.sqrt_nonneg _))
      (mul_nonneg (div_nonneg (by norm_num) hTPos.le) (Real.sqrt_nonneg _))
  have hrows := WeightedStackEstimates.controlledApprox_weightedStack r hRowNonneg hJBound
  have hFilterWeightLeFour : ∀ v : Option ℤ, ((ZetaTheory.Filter.nodeWeight v : ℝ≥0) : ℝ) ≤ 4 := by
    intro v
    rcases v with _ | u <;> simp [ZetaTheory.Filter.nodeWeight] <;> norm_num
  have hErrorProductNonneg : 0 ≤ (r : ℝ) * Real.sqrt (r + 1) * errorBound :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg r) (Real.sqrt_nonneg _)) hRowNonneg
  have hEachControlledApprox : ∀ i : Fin 3, ControlledApprox (StructuralData.smul (ZetaTheory.Filter.nodeWeight (ZetaTheory.Filter.nodeChoices i))
        (GradedFlag.pushNodeFamily (fun _ : σ₀ × Fin (r + 1) => q') (ZetaTheory.Filter.nodeChoices i) 0 (descendingWeightedStack r S.st.y)))
      (StructuralData.smul (ZetaTheory.Filter.nodeWeight (ZetaTheory.Filter.nodeChoices i))
        (GradedFlag.pushNodeFamily (fun _ : σ₀ × Fin (r + 1) => q') (ZetaTheory.Filter.nodeChoices i) 0
          (descendingWeightedStack r (StructuralData.stack fun a => (J a).toRationalApproximantFamily.toStructuralData))))
      (4 * (r * Real.sqrt (r + 1) * errorBound)) := fun i =>
    controlledApprox_mono (ControlledApprox.smul _ (GradedFlag.controlledApprox_pushed (q' := fun _ : σ₀ × Fin (r + 1) => q') _ 0 hrows))
      (mul_le_mul_of_nonneg_right (hFilterWeightLeFour _) hErrorProductNonneg)
  have hCert : admissiblePoint (![0, 1, 2] : Fin 3 → ℤ) (1, 0) := ⟨by norm_num, fun v => by simp⟩
  have hULeSmallPow : U ≤ sc.T ^ (1 / 1000 : ℝ) := by
    have := Real.rpow_nonneg hTPos.le (1 / 1000 : ℝ)
    linarith
  have hKAt := fun v => hK c hcK Θ B x w sc h η m r σ₀ g q q' modulus5 D R o ε U δ hS hSt hr1 hrm hmn hSize hQScale hlq
    hEncodedGe hEncodedLe2 hD0 hD1 hR1 hNonzero hONonneg hOBound4 hδ hULeSmallPow S v
  have h1 : ControlledApprox (ZetaTheory.Filter.combineNodes (Real.toNNReal (2 / 5 * h)) modulus5 fun v =>
        GradedFlag.pushNodeFamily (fun _ : σ₀ × Fin (r + 1) => q') v 0 (descendingWeightedStack r S.st.y))
      (ZetaTheory.Filter.combineNodes (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R₀) fun v =>
        GradedFlag.pushNodeFamily (fun _ : σ₀ × Fin (r + 1) => q') v 0 (descendingWeightedStack r S.st.y))
      (3 * (4 * (C₄ * r ^ 2 * o + sc.T ^ (-(9 / 10 : ℝ))) + 4 / (2 / 5 * h))) := by
    have h0 := ControlledApprox.smul 3 (averaged_close_of_radius_le ZetaTheory.Filter.three_injective hCert (by norm_num) hScaledHPos hEncodedBoundLeCardMulR
      (fun i => StructuralData.smul (ZetaTheory.Filter.nodeWeight (ZetaTheory.Filter.nodeChoices i))
        (GradedFlag.pushNodeFamily (fun _ : σ₀ × Fin (r + 1) => q') (ZetaTheory.Filter.nodeChoices i) 0 (descendingWeightedStack r S.st.y)))
      (fun i => by rw [hϖ]; exact hKAt (ZetaTheory.Filter.nodeChoices i)))
    refine controlledApprox_mono h0 (le_of_eq ?_)
    rw [hϖ]
    norm_num
  have h2 : ControlledApprox (ZetaTheory.Filter.combineNodes (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R₀) fun v =>
        GradedFlag.pushNodeFamily (fun _ : σ₀ × Fin (r + 1) => q') v 0 (descendingWeightedStack r S.st.y))
      (ZetaTheory.Filter.combineNodes (Real.toNNReal (2 / 5 * h)) (Fintype.card σ₀ * R₀) fun v =>
        GradedFlag.pushNodeFamily (fun _ : σ₀ × Fin (r + 1) => q') v 0 (descendingWeightedStack r (StructuralData.stack fun a => (J a).toRationalApproximantFamily.toStructuralData)))
      (3 * (4 * (r * Real.sqrt (r + 1) * errorBound) + 2 / (2 / 5 * h))) := by
    have h0 := ControlledApprox.smul 3 (ControlledApprox.averagedStructuralData ZetaTheory.Filter.three_injective hCert (by norm_num) hScaledHPos (Fintype.card σ₀ * R₀) hEachControlledApprox)
    refine controlledApprox_mono h0 (le_of_eq ?_)
    rw [hϖ]
    norm_num
  have h3 := hI c hcI Θ B x w sc h η m r σ₀ g hS hSt hr1 hrm hmn hSize hScaleOk hNonzero q q' hQScale hLogSmallQSum hq' J J₀ R₀
    hScaledHGSqLeR hRLeGFourth
  have hch := controlled_trans h1 (controlled_trans h2 h3)
  have hr0 : (10 * (r : ℝ≥0)) ≠ 0 := by
    have : (0 : ℝ≥0) < r := by exact_mod_cast hr1
    positivity
  have hScaledApprox := ControlledApprox.smul (10 * r : ℝ≥0)⁻¹ hch
  rw [WeightedStackEstimates.smul_smul3, inv_mul_cancel₀ hr0, WeightedStackEstimates.one_smul4] at hScaledApprox
  have hζ : ∀ α : σ₀ × Fin (r + 1), ∃ ζ : CellStableFamily w sc q' ((weightedBandProfile r (g α.1) α.2).toBoundedStep h η),
      ζ.toStructuralData = (J₀ α).toRationalApproximantFamily.toStructuralData ∧ PrimePowerApproximation.CellApproximationBounds ζ := fun α => PrimePowerApproximation.exists_regular_of_approximant hScaleOk hLogQPrimeLeSmallPow (J₀ α)
  choose ζ hZeta4 hCardZetaLeG using hζ
  refine ⟨ζ, hCardZetaLeG, ?_⟩
  have hpi : (StructuralData.stack fun α => (ζ α).toStructuralData) = StructuralData.stack fun α => (J₀ α).toRationalApproximantFamily.toStructuralData := by
    congr 1
    funext α
    exact hZeta4 α
  rw [hpi]
  refine controlledApprox_mono hScaledApprox ?_
  have hM : Real.sqrt (Fintype.card (σ₀ × Fin (r + 1)) : ℝ) =
      Real.sqrt (Fintype.card σ₀) * Real.sqrt ((r : ℝ) + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    push_cast
    exact Real.sqrt_mul (Nat.cast_nonneg _) _
  have hs1 : 1 ≤ Real.sqrt (Fintype.card σ₀ : ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hOneLeCardSigma)
  have hOneLeSqrtSucc : 1 ≤ Real.sqrt ((r : ℝ) + 1) := Real.one_le_sqrt.mpr (by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)])
  have hOneLeRealR : (1 : ℝ) ≤ r := by exact_mod_cast hr1
  have hu : sc.T ^ (-(9 / 10 : ℝ)) ≤ sc.T ^ (-(1 / 2 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hInvTLeNegHalfPow : 1 / sc.T ≤ sc.T ^ (-(1 / 2 : ℝ)) := by
    rw [one_div, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hInvHLeNegHalfPow : 1 / h ≤ sc.T ^ (-(1 / 2 : ℝ)) :=
    le_trans (one_div_le_one_div_of_le hTPos (by linarith)) hInvTLeNegHalfPow
  have hThetaPowAPos : 0 < Θ ^ A := Real.rpow_pos_of_pos hThetaPos A
  have hA2 : Θ ^ (A + 1) ≤ sc.T ^ (1 / 2 : ℝ) := by
    have h5 := Real.rpow_le_rpow (by positivity) (hThetaPowLeT _ hTwoAAddTwoLeC) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rwa [← Real.rpow_mul hThetaPos.le, show (2 * A + 2) * (1 / 2 : ℝ) = A + 1 by ring] at h5
  have hThetaPowAddOne : Θ ^ (A + 1) = Θ ^ A * Θ := by rw [Real.rpow_add hThetaPos, Real.rpow_one]
  have hHundredThetaPowLeSqrtT : 100 * Θ ^ A ≤ sc.T ^ (1 / 2 : ℝ) := by
    have h5 : 100 * Θ ^ A ≤ Θ ^ A * Θ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hHundredLeTheta hThetaPowAPos.le
    linarith
  have hτ : 100 * sc.T ^ (-(1 / 2 : ℝ)) ≤ Θ ^ (-A) := by
    rw [Real.rpow_neg hTPos.le, Real.rpow_neg hThetaPos.le]
    have hTHalfPowPos : 0 < sc.T ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hTPos _
    calc 100 * (sc.T ^ (1 / 2 : ℝ))⁻¹ = 100 / sc.T ^ (1 / 2 : ℝ) := by ring
      _ ≤ 100 / (100 * Θ ^ A) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hHundredThetaPowLeSqrtT
      _ = (Θ ^ A)⁻¹ := by field_simp
  have hv₁ : 100 * Θ ^ (-(A + 1)) ≤ Θ ^ (-A) := by
    rw [show -(A + 1) = -A + (-1) by ring, Real.rpow_add hThetaPos, Real.rpow_neg_one]
    have h5 : Θ⁻¹ ≤ (100 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hHundredLeTheta
    have hThetaNegPowPos : 0 < Θ ^ (-A) := Real.rpow_pos_of_pos hThetaPos _
    have h7 : Θ ^ (-A) * Θ⁻¹ ≤ Θ ^ (-A) * (100 : ℝ)⁻¹ := mul_le_mul_of_nonneg_left h5 hThetaNegPowPos.le
    linarith
  have hThetaPowNonneg : 0 ≤ Θ ^ (-(A + 1)) := (Real.rpow_pos_of_pos hThetaPos _).le
  have key := WeightedStackEstimates.combined_error_le_mul (r := (r : ℝ)) (C := C) (C₄ := C₄) (ε := ε) (o := o) (h := h) (T := sc.T)
    (s := Real.sqrt (Fintype.card σ₀)) (t := Real.sqrt ((r : ℝ) + 1)) (u := sc.T ^ (-(9 / 10 : ℝ)))
    (v := Θ ^ (-A)) (v₁ := Θ ^ (-(A + 1))) (τ := sc.T ^ (-(1 / 2 : ℝ))) hOneLeRealR hC4 (by linarith) hε0 hONonneg hs1 hOneLeSqrtSucc
    hTPos hHPos hu hInvTLeNegHalfPow hInvHLeNegHalfPow hτ hv₁ hThetaPowNonneg
  have hcoe : (((10 * (r : ℝ≥0))⁻¹ : ℝ≥0) : ℝ) = (10 * (r : ℝ))⁻¹ := by push_cast; ring
  rw [hcoe, hM, heI]
  refine le_trans (le_of_eq ?_) key
  ring

end ZetaTheory.DefectVanishesOn.LiftedFamilyEntropy
