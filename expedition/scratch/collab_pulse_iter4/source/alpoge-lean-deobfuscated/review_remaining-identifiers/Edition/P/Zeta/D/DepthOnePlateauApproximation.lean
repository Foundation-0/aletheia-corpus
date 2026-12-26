/- Reading edition
Combines the quantitative base bound and the stage dominance construction to derive depth
one plateau approximation from band and main approximation hypotheses.
-/

module
public import P.Zeta.B.BaseQuantitativeBoundAssembly
public import P.Zeta.G.GoodModuliForExponentialGridWindows
public import P.Zeta.P.ProfileConstructionInputStatements
public import P.Zeta.B.BlockApproximationToStageDominance
public import P.Zeta.P.PowerScaleDefectConstruction
public import P.Zeta.S.ScaleParameterMonotonicity
public import P.Zeta.T.TowerParameterRoundingBounds
public import P.Zeta.D.DyadicExponentAfterLinearDeductions
public import P.Zeta.L.LargeScalePowerAndLogEstimates
public import P.Zeta.T.TowerCardinalityAndDecayBounds
public import P.Zeta.D.DyadicThresholdInitialSegments

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.SieveParams.towerOutputBound

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.ProfileFamilyConstruction

open Classical

theorem depth_one_plateau_of_main_approx (hH : ZeroEstimates.BandApproximantExists) (hT : ZetaTheory.BlockIndex3.MainApproximation) : ZetaTheory.ProfileFamilyConstruction.DepthOnePlateauApproximation := by
  obtain ⟨baseThreshold, hB⟩ := ZetaTheory.Base.exists_base_quantitative_bound hH hT
  obtain ⟨auxThreshold, baseExponent3, K, hK1, hW⟩ := stageDominates_of_block_approximation hH
  refine ⟨max baseThreshold auxThreshold, 1 / 500, by norm_num, ?_⟩
  intro ce hce C₁ C₂ cg hC₂
  obtain ⟨weightConst, hW⟩ := hW ce (le_trans (le_max_right _ _) hce)
  obtain ⟨C₀, hC₀⟩ : ∃ C₀ : ℝ, C₀ = 8 * |C₁| + 28 := ⟨_, rfl⟩
  have hCZeroPos2 : 0 < C₀ := by rw [hC₀]; positivity
  obtain ⟨eps2, hEps, hB⟩ := hB ce (le_trans (le_max_left _ _) hce) C₀ (1 / 20) hCZeroPos2 (by norm_num) le_rfl
  obtain ⟨C, C', hCLower, hC', hB⟩ := hB (C₂ + 4)
  have hCNonneg : 0 ≤ C := by linarith
  refine ⟨max 6 (K * (2 * C' + 1)), ?_⟩
  intro ϑ A hTheta
  obtain ⟨Ab, hAbDef⟩ : ∃ Ab : ℝ, Ab = |A| + 8 * |C₁| + 28 := ⟨_, rfl⟩
  have hAbLower : 28 ≤ Ab := by rw [hAbDef]; linarith [abs_nonneg A, abs_nonneg C₁]
  have hCZeroLeAb : C₀ ≤ Ab := by rw [hAbDef, hC₀]; linarith [abs_nonneg A]
  obtain ⟨hb, hbBound, hB⟩ := hB ϑ Ab hTheta
  obtain ⟨P, hP⟩ : ∃ P : ℕ, P = ⌈2 * |C₁|⌉₊ + 3 := ⟨_, rfl⟩
  have hP1 : 2 * |C₁| + 3 ≤ (P : ℝ) := by
    rw [hP]; push_cast; linarith [Nat.le_ceil (2 * |C₁|)]
  have hP2 : (P : ℝ) ≤ 2 * |C₁| + 4 := by
    rw [hP]; push_cast; linarith [Nat.ceil_lt_add_one (show 0 ≤ 2 * |C₁| by positivity)]
  have hOneLeP : 1 ≤ P := by omega
  obtain ⟨exponent, hExponentEq⟩ : ∃ exponent : ℕ, exponent = max baseExponent3 1 := ⟨_, rfl⟩
  have hOneLeExponent : 1 ≤ exponent := by rw [hExponentEq]; exact le_max_right _ _
  have hBaseLeExponent : baseExponent3 ≤ exponent := by rw [hExponentEq]; exact le_max_left _ _
  obtain ⟨b₀, hb₀⟩ : ∃ b₀ : ℝ, b₀ = eps2 + 2 * |C₁| + 8 := ⟨_, rfl⟩
  refine ⟨max hb (max (exponent * b₀) (2 * Ab)), lt_max_of_lt_left hbBound, ?_⟩
  intro a
  obtain ⟨aPrime, scaleParam, hB⟩ := hB a
  obtain ⟨b, hbDef⟩ : ∃ b : ℝ, b = b₀ + |a| + |aPrime| + 2 * eps2 + 6 := ⟨_, rfl⟩
  obtain ⟨cS, hcSDef⟩ : ∃ cS : ℕ, cS = weightConst + 3000000 + cg + 1 := ⟨_, rfl⟩
  refine ⟨1000 * b + 2 * eps2 + |aPrime| + 2 * |C₁| + 20, max scaleParam (cS * ⌈b⌉₊), ?_⟩
  intro B
  obtain ⟨xB, hB⟩ := hB B
  obtain ⟨scale, -, hS⟩ := ZetaTheory.SieveParams.Sieve.eventually_admissibleDefect_rpow exponent cS ϑ (10 ^ 6 * (C + P + 2)) B hTheta hOneLeExponent (by omega)
  obtain ⟨xThreshold2, hN⟩ := PowerEstimates4.exists_threshold_le_and_le_rpow hTheta (max (max (10 ^ 4) (Real.exp 1)) (max C' (max C (4 * K))))
    (max (max (Real.exp 700) (10 ^ 5)) (10 * K))
  refine ⟨max xB (max scale xThreshold2), ?_⟩
  intro x hx η hEtaLower hEtaLe2 n hn1 hn2
  have hThresholdLe : xThreshold2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨hxLower, hMaxLe⟩ := hN x hThresholdLe
  have hTenFourLeX : (10 : ℝ) ^ 4 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hxLower
  have hCPrimeLeX : C' ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hxLower
  have hCLeX : C ≤ x :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) hxLower
  have hKx : 4 * K ≤ x :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)) hxLower
  have hx3 : (3 : ℝ) ≤ x := by linarith
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hnx : (n : ℝ) ≤ x :=
    hn2.trans ((Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (0.95 : ℝ) ≤ 1)).trans_eq (Real.rpow_one x))
  have hMaxLeN : max (max (Real.exp 700) (10 ^ 5)) (10 * K) ≤ (n : ℝ) := hMaxLe.trans hn1
  have hTenFiveLeN : (10 : ℝ) ^ 5 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hMaxLeN
  have hTenKLeN : 10 * K ≤ (n : ℝ) := le_trans (le_max_right _ _) hMaxLeN
  have hLogNGe : 700 ≤ Real.log n := by
    have h1 : Real.exp 700 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hMaxLeN
    have := Real.log_le_log (Real.exp_pos 700) h1
    rwa [Real.log_exp] at this
  have hTwoLeN : 2 ≤ n := by
    have : (2 : ℝ) ≤ n := by linarith
    exact_mod_cast this
  have hOneLeN : 1 ≤ n := by omega
  have hOneLeNReal2 : (1 : ℝ) ≤ n := by exact_mod_cast hOneLeN
  have hLogNNonneg : 0 ≤ Real.log (n : ℝ) := by linarith
  have hEtaSmall : η ≤ x ^ (-(2 * Ab)) :=
    hEtaLe2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_trans (le_max_right _ _) (le_max_right _ _))))
  have hEtaLeHb : η ≤ x ^ (-hb) := hEtaLe2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_max_left _ _)))
  have hEtaLeExp : η ≤ x ^ (-((exponent : ℝ) * b₀)) :=
    hEtaLe2.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_trans (le_max_left _ _) (le_max_right _ _))))
  have hEtaPos2 : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hEtaLower
  have hEtaLeInv : η ≤ x⁻¹ := by
    refine hEtaSmall.trans ?_
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have hEtaLeTiny : η ≤ 1 / 10 ^ 4 := hEtaLeInv.trans (by rw [one_div]; exact inv_anti₀ (by norm_num) hTenFourLeX)
  have hEtaLe : η ≤ 1 := by linarith
  obtain ⟨levelPower, eq, eq₁, hLevelPowerPos, hLevelPowerBound, heq, hExpBound, heq2, hB⟩ :=
    hB x (le_trans (le_max_left _ _) hx) η hEtaLower hEtaLeHb n hn1 hn2
  obtain ⟨hCeilPos, hWitness⟩ := PowerEstimates4.ceil_inv_neg_rpow_sq_bounds (n := n) hOneLeN hEps.le
  obtain ⟨hPowLeClogPow, h2b⟩ := PowerEstimates4.pow_two_clog_bounds hTwoLeN hOneLeP
  obtain ⟨hGridExpLower, hX⟩ := PowerEstimates4.floor_log_grid_exp_bounds (n := n) hOneLeN hEps.le hEtaPos2 hEtaLe
  have hBZeroLower2 : eps2 + 2 * |C₁| + 8 ≤ b₀ := le_of_eq hb₀.symm
  have hbNonneg : 0 ≤ b := by rw [hbDef, hb₀]; positivity
  have hbLower : 2 * eps2 + |aPrime| + 14 ≤ b := by rw [hbDef, hb₀]; linarith [abs_nonneg C₁, abs_nonneg a]
  have hTwoLeB0 : 2 ≤ b₀ := by rw [hb₀]; linarith [abs_nonneg C₁]
  have hBZeroLeB : b₀ ≤ b := by rw [hbDef]; linarith [abs_nonneg a, abs_nonneg aPrime]
  have hab : a ≤ b := by rw [hbDef, hb₀]; linarith [abs_nonneg C₁, abs_nonneg aPrime, le_abs_self a]
  have hOneLeCeilPow : 1 ≤ ⌈(x ^ b) ^ 1000⌉₊ :=
    Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (pow_pos (Real.rpow_pos_of_pos hx0 b) 1000)).ne'
  have h2h : (10 : ℝ) ^ 5 ≤ 2 ^ Nat.clog 2 (n ^ P) :=
    hTenFiveLeN.trans ((le_self_pow₀ hOneLeNReal2 (by omega)).trans hPowLeClogPow)
  have hMain := PowerEstimates4.log_dyadic_and_exp_le_rpow hx3 hOneLeN hnx hEps.le hCNonneg hCLeX hP2 h2b hBZeroLower2
  have hnm := PowerEstimates4.card_and_log_terms_le_rpow (κ := ⌈((n : ℝ) ^ (-eps2))⁻¹ ^ 2⌉₊) (N := levelPower) (by linarith) hOneLeN hnx hEps.le hWitness
    hLevelPowerBound hC' hCPrimeLeX hbLower
  have hG : (⌈C₂ * Real.log n⌉₊ : ℝ) + 1 ≤ C₂ * Real.log n + 2 := by
    linarith [Nat.ceil_lt_add_one (mul_nonneg hC₂ hLogNNonneg)]
  have hNonemptySpec : Nonempty (SmallIndexPair (1 / 20) n (Nat.clog 2 (n ^ P))) := selected_pairs_nonempty h2h
  refine ⟨n, Fin ⌈(x ^ b) ^ 1000⌉₊ × TaggedSmallIndex (Fin ⌈((n : ℝ) ^ (-eps2))⁻¹ ^ 2⌉₊ × Fin levelPower) (1 / 20) n
      (Nat.clog 2 (n ^ P)), inferInstance, inferInstance,
    ⟨(⟨0, hOneLeCeilPow⟩, ((⟨0, hCeilPos⟩, ⟨0, hLevelPowerPos⟩), Classical.choice hNonemptySpec))⟩,
    fun α => taggedThresholdCount η (1 / 20) n (Nat.clog 2 (n ^ P)) α.2, ⌈C₂ * Real.log n⌉₊, 6 * n,
    by linarith, le_rfl, ?_, ?_, fun ℓ k => selected_count_le_rank _ _ _ _ ℓ.2 k, ?_, Nat.le_ceil _, ?_, ?_, ?_⟩
  · intro ℓ k hk
    exact selected_counts_unit_interval_model hEtaPos2 (by norm_num) (by norm_num) ℓ.2 k hk
  · have hp := selected_counts_concentrated (Φ := Fin ⌈((n : ℝ) ^ (-eps2))⁻¹ ^ 2⌉₊ × Fin levelPower) (h₀ := Nat.clog 2 (n ^ P)) hEtaPos2 hEtaLeTiny hOneLeN
    exact ⟨fun ℓ k h1 h2 => hp.1 ℓ.2 k h1 h2, fun ℓ k hk => hp.2 ℓ.2 k hk⟩
  · exact PowerEstimates4.card_le_pow_two_of_fixed_squares (by linarith) hOneLeN hnx hEps.le hbNonneg hWitness hLevelPowerBound hP2 h2b
      (Nat.ceil_lt_add_one (pow_nonneg (Real.rpow_nonneg hx0.le b) 1000)).le
  · linarith [hG, mul_nonneg hC₂ hLogNNonneg]
  · exact (PowerEstimates4.height_and_scale_bounds hK1 hC' hOneLeN (by linarith)).2
  intro w sc h hs hsEq
  subst hsEq
  have hsB : ProfileScaleHypotheses ce scaleParam B x sc h := ZetaTheory.SieveParams.IndexSize.scaleParameters_mono hx1 (le_max_left _ _) hs
  have hsS : ProfileScaleHypotheses ce (cS * ⌈b⌉₊) B x sc h := ZetaTheory.SieveParams.IndexSize.scaleParameters_mono hx1 (le_max_right _ _) hs
  obtain ⟨hSt, hKs⟩ := hS (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx) hsS hn1 hn2 hTwoLeB0 hBZeroLeB hab
    hEtaLower hEtaLeExp hnm.1
  have hOneLeT : (1 : ℝ) ≤ sc.T := le_trans (by norm_num) sc.hundred_le_T
  have hOneLeH : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT).trans hsS.hPowLeH
  have hHNonneg : (0 : ℝ) ≤ h := by linarith
  have hOneLeLog : 1 ≤ Real.log (h * sc.T) := by
    have h1 : Real.exp 1 ≤ h * sc.T := by
      have := le_mul_of_one_le_left (by linarith : (0 : ℝ) ≤ sc.T) hOneLeH
      linarith [Real.exp_one_lt_d9, sc.hundred_le_T]
    have := Real.log_le_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at this
  have hStMono := ZetaTheory.SieveParams.Sieve.admissibleDefect.mono hx1 (show weightConst ≤ cS by omega) hBaseLeExponent le_rfl hSt
  have hRpowNonneg : 0 ≤ sc.T ^ (1 / 1000 : ℝ) := Real.rpow_nonneg (by linarith) _
  obtain ⟨ci⟩ := hB w sc h (2 / 5 * sc.T ^ (1 / 1000 : ℝ)) hsB le_rfl (by omega) (by linarith) le_rfl
  have hcop := PowerEstimates4.theta_ceil_and_error_bounds hSt.step.ge (show 3000000 ≤ cS by omega) hSt.step.pow_le
  have hGBound := PowerEstimates4.dyadic_exponent_remainder_bounds (G := ⌈C₂ * Real.log sc.n⌉₊) hC₂ hEps.le hLogNGe hExpBound (Real.exp_pos _) hX hG
  have hKeyEst := PowerEstimates4.error_le_neg_pow hx1 hOneLeN hnx hK1 hTenKLeN hP1 hP2 hPowLeClogPow h2b hC₀.ge hCZeroLeAb hEtaPos2 hEtaSmall
  have hSecondEst := PowerEstimates4.dyadic_scaled_error_le_neg_rpow hx1 (by linarith) hKx hnx h2b hP2 hAbDef.ge hEtaPos2 hEtaSmall
  haveI : Nonempty (Fin ⌈((sc.n : ℝ) ^ (-eps2))⁻¹ ^ 2⌉₊ × Fin levelPower) := ⟨(⟨0, hCeilPos⟩, ⟨0, hLevelPowerPos⟩)⟩
  refine ⟨PowerEstimates4.log_five_add_log_T_le_dyadic hOneLeT hOneLeH (show cg + 1 ≤ cS by omega) hSt.hLogHTLeN hTwoLeN, ?_⟩
  refine PowerEstimates4.approximation_bounds_mono hHNonneg (PowerEstimates4.height_and_scale_bounds hK1 hC' hOneLeN (by linarith)).1 le_rfl hcop.2.1
    (hKeyEst.trans (Real.rpow_le_rpow_of_exponent_le hOneLeNReal2 (neg_le_neg (le_abs_self C₁)))) hcop.2.2
    (hSecondEst.trans (Real.rpow_le_rpow_of_exponent_le hx1 (neg_le_neg (le_abs_self A))))
    (hW (x := x) (bound12 := x ^ b₀) (Θ := x ^ b) (h₀ := Nat.clog 2 (sc.n ^ P)) (N := ⌈(x ^ b) ^ 1000⌉₊)
      (G := ⌈C₂ * Real.log sc.n⌉₊) (eq := eq) (eq₁ := eq₁) (e'' := eq₁ - 3 * (1200 * sc.n) - 6 * sc.n)
      (baseHeight := C' * (sc.n : ℝ) ^ 2 * Real.log sc.n) (deltaScaled := C' * sc.n * Real.log sc.n)
      hx1 hStMono ⟨by linarith, by norm_num, by norm_num, hEtaPos2, by linarith, hOneLeN, hGridExpLower⟩ hGridExpLower (hX.trans hMain.2.2) ci
      (by linarith) (by linarith) (by positivity) hnm.2.1 ?d0 ?cardBoundCase ?e0 (le_of_eq (by ring))
      (Real.rpow_nonneg (by linarith) _) (Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num))
      (Real.sqrt_nonneg _) ?v0 ?sqrtSqLe hnm.2.2.2 (Real.rpow_nonneg hx0.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)) (Real.rpow_nonneg (by linarith) _)
      (Real.rpow_le_one_of_one_le_of_nonpos hOneLeNReal2 (by linarith)) (heq2.trans hMain.1) heq (hGBound.2.2.2.trans heq)
      (by rw [width_one_twentieth_eq]; exact hGBound.1) hGBound.2.1 hGBound.2.2.1
      (PowerEstimates4.scaled_mul_log_sq_le_sq hx3 hnx hOneLeN hCNonneg heq2 hOneLeH hOneLeT (by linarith [(Nat.cast_nonneg P : (0 : ℝ) ≤ P)]) hKs) (Nat.le_ceil _) hcop.1 h2h hMain.2.1
      (PowerEstimates4.scaled_succ_mul_log_le hx3 hnx hOneLeN h2b hOneLeLog (by linarith [(Nat.cast_nonneg P : (0 : ℝ) ≤ P)]) hKs)
      (hKeyEst.trans (Real.rpow_le_one_of_one_le_of_nonpos hOneLeNReal2 (neg_nonpos.mpr (abs_nonneg _))))
      (hSecondEst.trans (Real.rpow_le_one_of_one_le_of_nonpos hx1 (neg_nonpos.mpr (abs_nonneg _)))))
  case d0 => exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC'.le hHNonneg) (Nat.cast_nonneg _)) (sq_nonneg _)) hLogNNonneg
  case cardBoundCase =>
    calc _ = h * (C' * (Fintype.card ((Fin ⌈((sc.n : ℝ) ^ (-eps2))⁻¹ ^ 2⌉₊ × Fin levelPower) × Fin (sc.n + 1)) : ℝ) *
          (sc.n : ℝ) ^ 2 * Real.log sc.n) := by ring
      _ ≤ h * x ^ b := mul_le_mul_of_nonneg_left hnm.2.2.1 hHNonneg
  case e0 => exact mul_nonneg (mul_nonneg hC'.le (sq_nonneg _)) hLogNNonneg
  case v0 => exact mul_nonneg (mul_nonneg hC'.le (Nat.cast_nonneg _)) hLogNNonneg
  case sqrtSqLe =>
    rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (mul_nonneg hC'.le (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) hLogNNonneg)]
    exact le_of_eq (by ring)

end ZetaTheory.SieveParams.towerOutputBound
