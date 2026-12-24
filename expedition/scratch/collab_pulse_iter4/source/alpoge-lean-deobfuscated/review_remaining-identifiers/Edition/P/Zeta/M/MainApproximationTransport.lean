/- Reading edition
Transports approximation statements along equal profiles and combines the band approximant
and main approximation hypotheses to produce an approximation bound with error governed by
n³√(εκ) normalized by box size.
-/

module
public import P.Zeta.B.BaseWeightsAndAdmissibleData
public import P.Zeta.D.DisjointCopyReplication
public import P.Zeta.M.MainApproximationStatement
public import P.ZeroEstimates.C.ComponentStatementsForMainAssembly
public import P.Zeta.B.BaseTruncatedFamilyRegularity
public import P.Zeta.D.DyadicModulusApproximationComparison
public import P.Zeta.G.GeneralModulusApproximationComparison
public import P.Zeta.R.RescaledModulusChangeComparison
public import P.Zeta.M.ModulusRestrictionCertificateExistence
public import P.Zeta.B.BaseParameterMonotonicity
public import P.Zeta.B.BaseGridBandAndWeightIdentities
public import P.Zeta.B.BandBlockWeightBasicProperties
public import P.Zeta.G.GradedFamilyModulusContinuity
public import P.Zeta.S.ScaleArithmeticForEntropy
public import P.Zeta.I.InjectiveLiftCountBound

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.Base.DimensionReduction2

open ZetaTheory.Base ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.DefectVanishesOn

open Classical

theorem approx_family_congr {w : ZeroEstimates.Setup2} {sc : InfiniteDepthScaling} {q : ℕ} [NeZero q] {ι : Type} {a b : ι → ℕ → ℝ → ℝ≥0}
    (e : a = b) {P : (ι → StructuralData w (ZMod q)) → Prop}
    (h : ∀ ζ : ∀ i, CellStableFamily w sc q (a i), (∀ i, PrimePowerApproximation.CellApproximationBounds (ζ i)) → P fun i => (ζ i).toStructuralData) :
    ∀ ζ : ∀ i, CellStableFamily w sc q (b i), (∀ i, PrimePowerApproximation.CellApproximationBounds (ζ i)) → P fun i => (ζ i).toStructuralData := by
  subst e; exact h

set_option maxHeartbeats 800000 in
theorem main_approximation_bound (hH : ZeroEstimates.BandApproximantExists) (hT : BlockIndex3.MainApproximation) : ∃ ceThreshold : ℕ, ∀ ce : ℕ, ceThreshold ≤ ce →
    ∃ C : ℝ, 0 < C ∧ ∀ A : ℝ, ∃ C₁ K c : ℕ,
    ∀ (B x : ℝ) (w : ZeroEstimates.Setup2) (sc : InfiniteDepthScaling) (h η ε Θ U β : ℝ) (n κ kl logTwoSteps tetrahedralNumber R W q q₁ : ℕ) [NeZero q] [NeZero q₁],
      WideScaleApproximationBounds ce C₁ c B x sc h η ε Θ n κ kl logTwoSteps tetrahedralNumber R → 0 ≤ x → 0 < β → β ≤ 1 / 20 → η ≤ 1 / 10000 →
      (R : ℝ) ≤ twoFifths h * Θ ^ (C₁ + 1) →
      ((C₁ : ℝ) / ε) ^ n * sc.T ^ c ≤ q₁ → (q₁ : ℝ) * sc.T ^ 10 ≤ q → (q : ℝ) * sc.T ^ 10 ≤ W →
      (W : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * sc.T ^ c ≤ tetrahedralNumber →
      (tetrahedralNumber : ℝ) * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * (h * sc.T) ^ c ≤ Real.exp (3 * sc.n * Real.log sc.Y) →
      sc.T ^ (1 / 1000 : ℝ) / 4 ≤ U → U ≤ 2 / 5 * sc.T ^ (1 / 1000 : ℝ) →
    Nonempty (BlockApproximationData w sc h η β n (Fin κ) q q₁ (fun α => bandBlockWeight η n α.2) ⌊Real.log ε / η⌋
        (C * h * Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log tetrahedralNumber + n + Real.log (κ * n)))
        (Θ ^ K) (C * sc.T ^ (-(49 / 50 : ℝ)))
        (Real.sqrt (Fintype.card (Fin κ × Fin (n + 1)) * n * (Real.log ε⁻¹ + 2)) + (C * n ^ 3 * Real.sqrt (ε * κ) + C * PrimePowerApproximation.lowDigitSum sc 9))
        (3 * sc.n * Real.log sc.Y) U (Θ ^ (-A))
        ((C * n ^ 3 * Real.sqrt (ε * κ) + C * PrimePowerApproximation.lowDigitSum sc 9) / Real.sqrt (Fintype.card (Fin κ × Fin (n + 1))))
        (sc.T ^ (1 / 1000 : ℝ)) 2 0) := by
  have hTExists := hT
  obtain ⟨c₀, hLocal⟩ := hTExists
  obtain ⟨cHeight, otherCopy⟩ := integratedScore hH
  obtain ⟨el, hElSpec⟩ := model_integral_pos hH hT
  obtain ⟨ev, hEvSpec2⟩ := le_base_family_of_general_modulus hH
  obtain ⟨em, simplexFamily⟩ := meet2 hH
  obtain ⟨cExtra, hInvLogSpec⟩ := exists_restricted_package hH
  refine ⟨c₀ + cHeight + el + ev + em + cExtra, fun ce hce => ?_⟩
  obtain ⟨_, dimBound, cardExp, hHeightOrSubspace⟩ := hLocal ce (by omega)
  obtain ⟨localConst, otherCopy⟩ := otherCopy ce (by omega) dimBound cardExp
  obtain ⟨approxConst, approxExp, hEvSpec2⟩ := hEvSpec2 ce (by omega) dimBound cardExp
  obtain ⟨centralConst, cm, simplexFamily⟩ := simplexFamily ce (by omega)
  obtain ⟨stepConst, cr, hInvLogSpec⟩ := hInvLogSpec ce (by omega)
  obtain ⟨critBound, hCritDef⟩ : ∃ critBound : ℝ, critBound = 2 * ((localConst : ℝ) + 1) ^ 2 + 10 * ((dimBound : ℝ) + 1) + 100 := ⟨_, rfl⟩
  refine ⟨critBound, by rw [hCritDef]; positivity, fun A => ?_⟩
  obtain ⟨lowConst, cl, hElSpec⟩ := hElSpec ce (by omega) dimBound cardExp (A + 2)
  obtain ⟨C₁, hC₁⟩ : ∃ C₁ : ℕ, C₁ = dimBound + localConst + approxConst + centralConst + stepConst + lowConst + 16 := ⟨_, rfl⟩
  obtain ⟨ch, otherCopy⟩ := otherCopy (C₁ + 1)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = C₁ + 1 + localConst + approxConst + centralConst + stepConst + 1 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = 20000 * (K + ⌈A⌉₊ + 10) + c₀ + cardExp + approxExp + cm + cr + cl + ch := ⟨_, rfl⟩
  refine ⟨C₁, K, c, ?_⟩
  intro B x w sc h η ε Θ U β n κ kl logTwoSteps tetrahedralNumber R W q q₁ _ _ hS hx hβ hβ' hη hR hq₁ hqScale hqW hWBound hNY hU₁ hU₂
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : 0 < sc.T := by linarith
  have hThetaOne : (1 : ℝ) ≤ Θ := by linarith [hS.theta_ge_hundred]
  have hn1 : 1 ≤ n := hS.m_pos
  have hOneLeN : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hOneLeEpsInv : (1 : ℝ) ≤ ε⁻¹ := (one_le_inv₀ hS.ε_pos).mpr (by linarith [hS.epsBound])
  have hOneLeKappa : (1 : ℝ) ≤ κ := by
    rw [hS.hKeyEq]; exact (one_le_pow₀ hOneLeEpsInv).trans (Nat.le_ceil _)
  have hKappaN : (1 : ℝ) ≤ (κ : ℝ) * n := one_le_mul_of_one_le_of_one_le hOneLeKappa hOneLeN
  have hTPowLeH : sc.T ^ c ≤ h := hS.scale9.hPowLeH
  have hOneLeTPow : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ hOneLeT
  have hOneLeH : (1 : ℝ) ≤ h := hOneLeTPow.trans hTPowLeH
  have hOneLeHT : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
  have hOneLeQ : (1 : ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q)
  have hOneLeTPowTen : (1 : ℝ) ≤ sc.T ^ 10 := one_le_pow₀ hOneLeT
  have hOneLeW2 : (1 : ℝ) ≤ W := (one_le_mul_of_one_le_of_one_le hOneLeQ hOneLeTPowTen).trans hqW
  have hOneLeC : (1 : ℝ) ≤ C₁ := by exact_mod_cast (show 1 ≤ C₁ by omega)
  have hMonotone : ∀ (a y : ℝ) (C' c' : ℕ), 1 ≤ a → 1 ≤ y → C' ≤ C₁ → c' ≤ c →
      a * (C' : ℝ) ^ n * ((κ : ℝ) * n) ^ C' * y ^ c' ≤ a * (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ * y ^ c := by
    intro a y C' c' ha hy hC hc'
    have ha0 : 0 ≤ a := by linarith
    have hy0 : 0 ≤ y := by linarith
    have h1 : (C' : ℝ) ^ n ≤ (C₁ : ℝ) ^ n := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hC) n
    have h2 : ((κ : ℝ) * n) ^ C' ≤ ((κ : ℝ) * n) ^ C₁ := pow_le_pow_right₀ hKappaN hC
    have h3 : y ^ c' ≤ y ^ c := pow_le_pow_right₀ hy hc'
    apply mul_le_mul _ h3 (pow_nonneg hy0 _) (mul_nonneg (mul_nonneg ha0 (by positivity)) (by positivity))
    apply mul_le_mul _ h2 (by positivity) (mul_nonneg ha0 (by positivity))
    exact mul_le_mul_of_nonneg_left h1 ha0
  have hOneLeW : (1 : ℝ) ≤ tetrahedralNumber := le_trans (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hOneLeW2 (one_le_pow₀ hOneLeC)) (one_le_pow₀ hKappaN)) hOneLeTPow) hWBound
  have : NeZero W := ⟨by exact_mod_cast (show (W : ℝ) ≠ 0 by linarith)⟩
  have : NeZero tetrahedralNumber := ⟨by exact_mod_cast (show (tetrahedralNumber : ℝ) ≠ 0 by linarith)⟩
  have hThetaPowLeRoot : ∀ k p : ℕ, 0 < k → k * p ≤ c → Θ ^ p ≤ sc.T ^ ((k : ℝ)⁻¹) :=
    fun k p hk hp => ScaleArith.theta_pow_le_T_root hThetaOne hS.hThetaPowBound hk hp
  have hThousand : ∀ p : ℕ, 1000 * p ≤ c → Θ ^ p ≤ sc.T ^ (1 / 1000 : ℝ) := by
    intro p hp
    have := hThetaPowLeRoot 1000 p (by norm_num) hp
    rwa [show ((1000 : ℕ) : ℝ)⁻¹ = (1 / 1000 : ℝ) by norm_num] at this
  have hOneLeTRpow : (1 : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ) := Real.one_le_rpow hOneLeT (by norm_num)
  have hRpowThousandLe : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hRpowHundredLe : sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hLogTLe2 : 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) / 20 := ScaleArith.log_T_le_root hTPos
    ((pow_le_pow_left₀ (by norm_num) hS.theta_ge_hundred 10).trans (hThetaPowLeRoot 2000 10 (by norm_num) (by omega)))
  have hDigitSumNonneg : ∀ i, 0 ≤ PrimePowerApproximation.lowDigitSum sc i := fun i => by unfold PrimePowerApproximation.lowDigitSum; exact Real.rpow_nonneg hTPos.le _
  have hDigitSumMono2 : ∀ i j : ℕ, i ≤ j → PrimePowerApproximation.lowDigitSum sc i ≤ PrimePowerApproximation.lowDigitSum sc j := by
    intro i j hij
    unfold PrimePowerApproximation.lowDigitSum
    apply Real.rpow_le_rpow_of_exponent_le hOneLeT
    have : ((1 : ℝ) / 3) ^ j ≤ (1 / 3) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) hij
    linarith
  have hThetaPos : 0 < Θ := by linarith
  have hDigitSumNine : PrimePowerApproximation.lowDigitSum sc 9 ≤ Θ ^ (-A) / 100 := by
    unfold PrimePowerApproximation.lowDigitSum; exact ScaleArith.T_neg_pow_le_theta_neg hTPos hS.theta_ge_hundred (hThetaPowLeRoot 19683 _ (by norm_num) (by omega))
  have hS0 := hS.mono hx (show 0 ≤ C₁ by omega) (show c₀ ≤ c by omega)
  have hST := hS.mono hx (show dimBound ≤ C₁ by omega) (show cardExp ≤ c by omega)
  have hMonoLocal := hS.mono hx (show localConst ≤ C₁ by omega) (show ch ≤ c by omega)
  have hMonoLow := hS.mono hx (show lowConst ≤ C₁ by omega) (show cl ≤ c by omega)
  have hMonoApprox := hS.mono hx (show approxConst ≤ C₁ by omega) (show approxExp ≤ c by omega)
  have hMonoCentral := hS.mono hx (show centralConst ≤ C₁ by omega) (show cm ≤ c by omega)
  have hMonoStep := hS.mono hx (show stepConst ≤ C₁ by omega) (show cr ≤ c by omega)
  have hWideScale : ScaleConditions2 c₀ sc hS.baseGridPoint := by
    refine ⟨⟨?_, hS.hGridInvBetaLeTau⟩, hS0.wide⟩
    rw [hS.scale9.eEq]
    exact inv_anti₀ (pow_pos hTPos _) (pow_le_pow_right₀ hOneLeT (by omega))
  have hϖ : ((twoFifths h : ℝ≥0) : ℝ) = 2 / 5 * h := by
    unfold twoFifths; exact Real.coe_toNNReal _ (by linarith)
  have hRT : (R : ℝ) ≤ twoFifths h * sc.T := by
    refine hR.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (pow_le_pow_right₀ hThetaOne (by omega)).trans hS.hThetaPowBound
  obtain ⟨𝓔, hPowNeZero, hinj, hBounded, hEProps⟩ := hHeightOrSubspace w sc hS.baseGridPoint hWideScale hST.wide hST.hInput3 hST.scale9.lambdaLower hS.scale9.eEq hS.prime_power_scale_of_bounds
    ε Θ n κ hS.ε_pos hS.epsBound (by show η ≤ 1 / 10; linarith [hS.eta_le_one_div_fifty]) hS.hKeyEq hn1 hS.mLeN hS.hmLeTheta2 hS.hKappaLeTheta hS.hInvEpsLeTheta
    hS.hNLogYLeTheta hS.theta_ge_hundred hST.hThetaLower3 hST.hThetaPowBound (twoFifths h) kl kl logTwoSteps le_rfl (le_of_eq rfl)
    (by
      rw [hϖ]; simp only [WideScaleApproximationBounds.baseGridPoint, baseGrid2]
      rw [mul_assoc h, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one])
    hS.hKTwoEq hS.kl_eq tetrahedralNumber hST.alphaSizeBound hS.hNLeTwoTheta
  obtain ⟨-, hEMem, hRSpec4, -⟩ := hEProps R hST.radiusLower hRT
  have hLocalBounds := otherCopy B x w sc h η ε Θ n κ kl logTwoSteps tetrahedralNumber R hMonoLocal 𝓔 ⟨hPowNeZero, hinj, hBounded⟩ hR
  have hCastLeTheta : ∀ C' : ℕ, C' ≤ C₁ → (C' : ℝ) ≤ Θ := fun C' h' => le_trans (by exact_mod_cast h') hS.hThetaLower3
  have hNLeTheta : (n : ℝ) ≤ Θ := hS.hmLeTheta2
  have hKappaLeTheta2 : (κ : ℝ) ≤ Θ := hS.hKappaLeTheta
  have hLogQLeTheta : Real.log (tetrahedralNumber : ℝ) ≤ Θ := hS.hNLeTwoTheta
  have hLogKappaN : 0 ≤ Real.log ((κ : ℝ) * n) := Real.log_nonneg hKappaN
  have hLogQNonneg : 0 ≤ Real.log (tetrahedralNumber : ℝ) := Real.log_nonneg hOneLeW
  have hVarpiLeH : (twoFifths h : ℝ) ≤ h := by rw [hϖ]; linarith
  have hCLeTheta : (localConst : ℝ) ≤ Θ := hCastLeTheta localConst (by omega)
  obtain ⟨auxBound, hX⟩ := ScaleArith.entropy_term_bounds2 (localConst := localConst) hS.theta_ge_hundred hCLeTheta hNLeTheta hKappaLeTheta2 hKappaN hOneLeW hLogQLeTheta (by positivity) hVarpiLeH
    ((pow_le_pow_right₀ hThetaOne (by omega)).trans hS.hThetaPowBound)
  have hTermNonneg : 0 ≤ (localConst : ℝ) * twoFifths h * n ^ 2 * (κ * (n + 1) * (Real.log tetrahedralNumber + localConst * n + localConst * Real.log (κ * n))) + sc.T ^ ch :=
    add_nonneg auxBound (pow_nonneg hTPos.le _)
  have hInvFive : (5 * (n : ℝ))⁻¹ ≤ 1 / 5 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hInvFiveNonneg : (0 : ℝ) ≤ (5 * (n : ℝ))⁻¹ := by positivity
  have hMulLeRight := mul_le_mul_of_nonneg_right hInvFive hTermNonneg
  have hProdNonneg := mul_nonneg hInvFiveNonneg hTermNonneg
  have hTs : ∀ c' : ℕ, c' + 1 ≤ c → sc.T ^ c' * 100 ≤ h := by
    intro c' hc'
    have h1 : sc.T ^ (c' + 1) ≤ h := (pow_le_pow_right₀ hOneLeT hc').trans hTPowLeH
    rw [pow_succ] at h1
    have := mul_le_mul_of_nonneg_left sc.hundred_le_T (pow_nonneg hTPos.le c')
    linarith
  have hHundredH : 100 * h ≤ h * sc.T := by
    have := mul_le_mul_of_nonneg_left sc.hundred_le_T (show (0 : ℝ) ≤ h by linarith)
    linarith
  have hThetaPowGap : ∀ a : ℕ, a + 1 ≤ K → Θ ^ a * 100 ≤ Θ ^ K := by
    intro a ha
    calc Θ ^ a * 100 ≤ Θ ^ a * Θ := mul_le_mul_of_nonneg_left hS.theta_ge_hundred (pow_nonneg hThetaPos.le _)
      _ = Θ ^ (a + 1) := (pow_succ _ _).symm
      _ ≤ Θ ^ K := pow_le_pow_right₀ hThetaOne ha
  have hThetaKLe : Θ ^ K ≤ sc.T ^ (1 / 1000 : ℝ) := hThousand K (by omega)
  have hThetaPowK : 100 ≤ Θ ^ K := by have := hThetaPowGap 0 (by omega); rw [pow_zero, one_mul] at this; exact this
  have hTNegPowNonneg : (0 : ℝ) ≤ sc.T ^ (-(49 / 50 : ℝ)) := Real.rpow_nonneg hTPos.le _
  have hTNegPowLeOne : sc.T ^ (-(49 / 50 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hOneLeT (by norm_num)
  have hThetaSqLe : Θ ^ 2 ≤ sc.T ^ (1 / 1000 : ℝ) := hThousand 2 (by omega)
  have hThetaCubeLe : Θ ^ 3 ≤ sc.T ^ (1 / 1000 : ℝ) := hThousand 3 (by omega)
  have hThetaSq2 : (10000 : ℝ) ≤ Θ ^ 2 := by nlinarith only [hS.theta_ge_hundred]
  have hCubeBound : 5 * (100 * (n : ℝ) + 2) + 100 ≤ Θ ^ 3 := by
    have : Θ * 10000 ≤ Θ ^ 3 := by
      have := mul_le_mul_of_nonneg_left hThetaSq2 hThetaPos.le
      have e : Θ * Θ ^ 2 = Θ ^ 3 := by ring
      linarith
    linarith
  have hSqrtTermNonneg : 0 ≤ (dimBound : ℝ) * n ^ 3 * Real.sqrt (ε * κ) := by positivity
  have hDigitSumSeven := hDigitSumMono2 7 9 (by norm_num)
  have hDigitSumTwo := hDigitSumMono2 2 9 (by norm_num)
  have hEstSeven := hDigitSumNonneg 7
  have hEstNine := hDigitSumNonneg 9
  have hThetaNegPowNonneg : (0 : ℝ) ≤ Θ ^ (-(A + 2)) := Real.rpow_nonneg hThetaPos.le _
  have hThetaPowNonneg : (0 : ℝ) ≤ Θ ^ (C₁ + 1 + localConst) := pow_nonneg hThetaPos.le _
  have hThetaApproxNonneg : (0 : ℝ) ≤ Θ ^ approxConst := pow_nonneg hThetaPos.le _
  have hm0 : (0 : ℝ) ≤ Θ ^ centralConst := pow_nonneg hThetaPos.le _
  have hr0 : (0 : ℝ) ≤ Θ ^ stepConst := pow_nonneg hThetaPos.le _
  have hTPowNonneg3 : (0 : ℝ) ≤ sc.T ^ approxExp := pow_nonneg hTPos.le _
  have hTPowCmNonneg : (0 : ℝ) ≤ sc.T ^ cm := pow_nonneg hTPos.le _
  have hTPowCrNonneg : (0 : ℝ) ≤ sc.T ^ cr := pow_nonneg hTPos.le _
  have hTApprox := hTs approxExp (by omega)
  have hTm := hTs cm (by omega)
  have hTr := hTs cr (by omega)
  have hTh := hTs ch (by omega)
  have hScaledNonneg : (0 : ℝ) ≤ approxConst * Θ ^ (-(A + 2)) := mul_nonneg (Nat.cast_nonneg _) hThetaNegPowNonneg
  have hPowLocal := hThetaPowGap (C₁ + 1 + localConst) (by omega)
  have hPowFam := hThetaPowGap approxConst (by omega)
  have hPowCentral := hThetaPowGap centralConst (by omega)
  have hPowStep := hThetaPowGap stepConst (by omega)
  have hLogCardBound : Real.log 𝓔.card + (Fintype.card (Fin κ × Fin (n + 1)) : ℝ) * Real.log tetrahedralNumber
      ≤ sc.T ^ (1 / 1000 : ℝ) := by
    refine (LiftCount.log_card_add_mul_log_le_of_injective 𝓔 hPowNeZero hinj (by positivity) hBounded).trans ?_
    have hcard : ((Fintype.card (Fin κ × Fin (n + 1)) : ℕ) : ℝ) = κ * (n + 1) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have hSuccLeTheta : ((dimBound + 1 : ℕ) : ℝ) ≤ Θ := hCastLeTheta (dimBound + 1) (by omega)
    push_cast at hSuccLeTheta
    exact ScaleArith.log_card_box_le2 hS.theta_ge_hundred hSuccLeTheta hNLeTheta hKappaLeTheta2 hOneLeN hOneLeKappa hOneLeW hLogQLeTheta (hThousand 6 (by omega))
  obtain ⟨hSel, hApproxSpec, span_eq_top_of_growth, affine_coord_mem_of_corresponds⟩ := hEvSpec2 B x w sc h η ε Θ n κ kl logTwoSteps tetrahedralNumber R hMonoApprox 𝓔 ⟨hPowNeZero, hinj, hBounded⟩
    (U + 30 * Real.log sc.T) (Θ ^ (-(A + 2))) _ (sc.T ^ (1 / 1000 : ℝ)) _ _ _ _ _
    (le_trans (hMonotone _ _ _ _ hOneLeW hOneLeHT (by omega) (by omega)) hNY)
    (by linarith [hOneLeTRpow]) (by linarith) le_rfl hLogCardBound (by positivity) (by linarith)
    hTermNonneg (by linarith) (one_le_pow₀ hThetaOne) (by linarith) hThetaNegPowNonneg (by linarith) hEstSeven hTNegPowNonneg
    (by
      intro Q _ hQ hQCond hQBound hQSpec J
      obtain ⟨k, rfl⟩ := hQ
      have hLogTwoPow : Real.log ((2 ^ k : ℕ) : ℝ) = k * Real.log 2 := by push_cast; exact Real.log_pow 2 k
      refine hElSpec B x w sc h η ε Θ n κ kl logTwoSteps tetrahedralNumber R hMonoLow 𝓔 ⟨hPowNeZero, hinj, hBounded⟩ k ?_ (by rw [← hLogTwoPow]; exact hQBound)
        (by rw [← hLogTwoPow]; linarith) J
      have h3 : Real.exp (3 * sc.n * Real.log sc.Y) ≤ (2 : ℝ) ^ k := by
        rw [← Real.exp_log (show (0 : ℝ) < 2 ^ k by positivity), Real.log_pow]
        exact Real.exp_le_exp.mpr (by rw [← hLogTwoPow]; exact hQBound)
      exact le_trans (le_trans (hMonotone _ _ _ _ hOneLeW hOneLeHT (by omega) (by omega)) hNY) h3)
    hRSpec4 (asymp_monotone_mono_scale hEMem (by positivity) (hThousand dimBound (by omega))) hLocalBounds
  have hQOneLeW : (q₁ : ℝ) ≤ W := by
    have := le_mul_of_one_le_right (show (0 : ℝ) ≤ q₁ by positivity) hOneLeTPowTen
    have := le_mul_of_one_le_right (show (0 : ℝ) ≤ q by positivity) hOneLeTPowTen
    linarith
  have hQOneBound : ∀ (a : ℝ) (c' : ℕ), 0 ≤ a → a ≤ C₁ → c' ≤ c → (a / ε) ^ n * sc.T ^ c' ≤ q₁ := by
    intro a c' ha hac hc'
    refine le_trans ?_ hq₁
    apply mul_le_mul _ (pow_le_pow_right₀ hOneLeT hc') (pow_nonneg hTPos.le _) (pow_nonneg (div_nonneg (Nat.cast_nonneg _) hS.ε_pos.le) _)
    exact pow_le_pow_left₀ (div_nonneg ha hS.ε_pos.le) (div_le_div_of_nonneg_right hac hS.ε_pos.le) n
  have hWProdLeQ : (W : ℝ) * (dimBound : ℝ) ^ n * ((κ : ℝ) * n) ^ dimBound * sc.T ^ cardExp ≤ tetrahedralNumber :=
    le_trans (hMonotone _ _ _ _ hOneLeW2 hOneLeT (by omega) (by omega)) hWBound
  have hWLower : ((dimBound : ℝ) / ε) ^ n * sc.T ^ cardExp ≤ W :=
    (hQOneBound _ _ (Nat.cast_nonneg _) (by exact_mod_cast (show dimBound ≤ C₁ by omega)) (by omega)).trans hQOneLeW
  have hWEq6 := approx_family_congr (q := W) (funext fun α => tieredWeight_eq_toBoundedStep hMonoApprox.hh hMonoApprox.hη hMonoApprox.eta_le_one_div_fifty kl logTwoSteps α)
    (P := fun f => Le liftAdd (projectedBaseFamily (w := w) 𝓔 tetrahedralNumber (twoFifths h) R) (StructuralData.stack f)
      ((dimBound : ℝ) * n ^ 3 * Real.sqrt (ε * κ) + PrimePowerApproximation.lowDigitSum sc 7 + PrimePowerApproximation.lowDigitSum sc 9))
    (hApproxSpec W hWProdLeQ hWLower)
  have hWTenLe : (W : ℝ) * sc.T ^ 10 ≤ tetrahedralNumber := by
    refine le_trans ?_ hWBound
    have a1 : (1 : ℝ) ≤ (C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁ := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hOneLeC) (one_le_pow₀ hKappaN)
    have a3 : sc.T ^ 10 ≤ sc.T ^ c := pow_le_pow_right₀ hOneLeT (by omega)
    calc (W : ℝ) * sc.T ^ 10 ≤ (W * ((C₁ : ℝ) ^ n * ((κ : ℝ) * n) ^ C₁)) * sc.T ^ c :=
          mul_le_mul (le_mul_of_one_le_right (by linarith) a1) a3 (by positivity) (by positivity)
      _ = _ := by ring
  have hSixteenLeC : (16 : ℝ) ≤ C₁ := by exact_mod_cast (show 16 ≤ C₁ by omega)
  obtain ⟨ratio_second_coordinate, hRepProp, hStepBound5, hRepSpec⟩ := simplexFamily B x w sc h η ε Θ n κ kl logTwoSteps tetrahedralNumber R hMonoCentral W
    hWTenLe ((hQOneBound 16 cm (by norm_num) hSixteenLeC (by omega)).trans hQOneLeW) (projectedBaseFamily (w := w) 𝓔 tetrahedralNumber (twoFifths h) R) _ _ _ _ _ _ _ _ _
    (by linarith [one_le_pow₀ (n := C₁ + 1 + localConst) hThetaOne]) (by linarith)
    (add_nonneg (mul_nonneg hInvFiveNonneg hTermNonneg) hTPowNonneg3) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith) (by positivity) (by linarith) le_rfl (by linarith) (by linarith) affine_coord_mem_of_corresponds span_eq_top_of_growth hSel hWEq6
  obtain ⟨I, -⟩ := hInvLogSpec B x w sc h η ε Θ n κ kl logTwoSteps tetrahedralNumber R hMonoStep β hβ' W q q₁ hWTenLe hqW hqScale
    (hQOneBound 16 cr (by norm_num) hSixteenLeC (by omega))
    (rescaledChangeModulus W (projectedBaseFamily (w := w) 𝓔 tetrahedralNumber (twoFifths h) R)) _ _ _ _ _ _ _ _
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by positivity) (by linarith) (by linarith) (by linarith) ratio_second_coordinate hRepProp hStepBound5 hRepSpec
  have hk₀ : (⌊Real.log ε / η⌋ : ℤ) = -(kl : ℤ) := by
    have ha : 0 ≤ Real.log ε⁻¹ / η := div_nonneg (Real.log_nonneg hOneLeEpsInv) hS.hη.le
    rw [hS.kl_eq, show Real.log ε / η = -(Real.log ε⁻¹ / η) by rw [Real.log_inv]; ring, Int.floor_neg]
    congr 1
    exact (Int.natCast_ceil_eq_ceil ha).symm
  rw [hk₀]
  have hHundredLeK2 : 100 ≤ critBound := by
    rw [hCritDef]; linarith [sq_nonneg ((localConst : ℝ) + 1), (Nat.cast_nonneg dimBound : (0 : ℝ) ≤ dimBound)]
  have hFiveScale : 5 * ((dimBound : ℝ) * n ^ 3 * Real.sqrt (ε * κ)) ≤ critBound * n ^ 3 * Real.sqrt (ε * κ) := by
    have h1 : 5 * (dimBound : ℝ) ≤ critBound := by
      rw [hCritDef]; linarith [sq_nonneg ((localConst : ℝ) + 1), (Nat.cast_nonneg dimBound : (0 : ℝ) ≤ dimBound)]
    have h2 : (0 : ℝ) ≤ n ^ 3 * Real.sqrt (ε * κ) := by positivity
    linarith [mul_le_mul_of_nonneg_right h1 h2]
  have h32 : 32 * PrimePowerApproximation.lowDigitSum sc 9 ≤ critBound * PrimePowerApproximation.lowDigitSum sc 9 := mul_le_mul_of_nonneg_right (by linarith) hEstNine
  have hA2 : (approxConst : ℝ) * Θ ^ (-(A + 2)) ≤ Θ ^ (-A) / 100 := ScaleArith.count_mul_theta_le hS.theta_ge_hundred (hCastLeTheta approxConst (by omega))
  have hThetaNegANonneg : (0 : ℝ) ≤ Θ ^ (-A) := Real.rpow_nonneg hThetaPos.le _
  refine ⟨(BlockApproximationData.mono I ?_ ?_ ?_ ?_ le_rfl ?_ ?_ ?_ le_rfl le_rfl).choose⟩
  ·
    have hcard : ((Fintype.card (Fin κ × Fin (n + 1)) : ℕ) : ℝ) = κ * (n + 1) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [hcard]
    have hKLower6 : (localConst : ℝ) * (localConst + 1) + 1 ≤ critBound := by
      rw [hCritDef]; nlinarith only [Nat.cast_nonneg (α := ℝ) localConst, Nat.cast_nonneg (α := ℝ) dimBound]
    exact ScaleArith.error_sum_le2 hOneLeN hOneLeKappa hOneLeW hOneLeH hVarpiLeH (pow_nonneg hTPos.le _) hTh hTPowNonneg3 hTApprox hTPowCmNonneg hTm hTPowCrNonneg hTr hKLower6
  ·
    linarith
  ·
    linarith [mul_le_mul_of_nonneg_right (show (12 : ℝ) ≤ critBound by linarith) hTNegPowNonneg]
  ·
    have hsq : Real.sqrt ((Fintype.card (Fin κ × Fin (n + 1)) : ℝ) * (n * (Real.log ε⁻¹ + 2)))
        = Real.sqrt ((Fintype.card (Fin κ × Fin (n + 1)) : ℝ) * n * (Real.log ε⁻¹ + 2)) := by rw [mul_assoc]
    linarith
  ·
    linarith
  ·
    linarith
  ·
    refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
    linarith

end ZetaTheory.Base.DimensionReduction2
