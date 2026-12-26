/- Reading edition
Under the band approximation hypothesis and scale constraints, restricts a witness to
positive levels. The new bounds allow an increase of h/N in size and an additional error
of T^(-19/20).
-/

module

public import P.Zeta.C.CombinedShiftedGridProfiles
public import P.Zeta.B.BandProfileApproximationStructures
public import P.Zeta.S.ScaleParameterHypotheses
public import P.Zeta.P.ProfileFamilyScaleConditions
public import P.Zeta.B.BandApproximantAssembly
public import P.Zeta.S.ShiftedProfileStageDefinitions
public import P.Zeta.P.ProfileIndexPartitionAndScaleBounds
public import P.Zeta.G.GoodModuliForExponentialGridWindows
public import P.Zeta.F.FlatBoxSumsAndCoordinateProjection
public import P.Zeta.B.BalancedBoxMapsAndWeightOperations
public import P.Zeta.P.PathApproximationStability
public import P.Zeta.C.ControlledApproximationStability
public import P.Zeta.C.CoordinateSplitDomination

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.DefectVanishesOn.GridAssembly

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound ZetaTheory.DefectVanishesOn

open Classical

open ZetaTheory.DefectVanishesOn.GridAssembly.IndexPartition

set_option maxHeartbeats 800000 in
theorem approximation_of_band_approximant_exists (hH : BandApproximantExists) : ∃ threshold3 : ℕ, ∀ ce : ℕ, threshold3 ≤ ce → ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ (Θ B x : ℝ) (w : Setup2) (sc : InfiniteDepthScaling) (h η : ℝ) (n m r : ℕ) (Λ : Type) [Fintype Λ] [DecidableEq Λ]
      [Nonempty Λ] (f : Λ → ℤ → ℕ) (e₀ side N : ℕ) (E ρ o ε U δ : ℝ),
    ProfileFamilyConstruction.ProfileScaleHypotheses ce c B x sc h → sc.n = n → BandScaleBounds c Θ sc h η (Fintype.card (Λ × Fin (m + 1))) →
    c * Real.log (h * sc.T) ≤ n → r < m → m ≤ n → UnitIntervalModel η f → (∀ ℓ k, f ℓ k ≤ m) →
    Θ ^ 25 ≤ N → (N : ℝ) ≤ sc.T ^ (1 / 2000 : ℝ) → e₀ ≤ side → side * Real.log 2 ≤ Θ →
    sc.Y ^ (3 * sc.n) * (h * sc.T) ^ c ≤ 2 ^ side → η ≤ (side * Real.log 2) ^ (-3 : ℝ) →
    0 ≤ E → N * stageDegreeBound2 h η m f (fun s => if s = 0 then e₀ else side) E ≤ h * sc.T / 4 → ρ ≤ Θ →
    0 ≤ ε → ε ≤ 1 / 4 → 0 ≤ o → o ≤ sc.T ^ (-(6 / 10 : ℝ)) → 0 ≤ δ → sc.T ^ (1 / 1000 : ℝ) / 10 ≤ U →
    U ≤ sc.T ^ (1 / 1000 : ℝ) / 2 →
    stageDominates w sc h η m f (fun s => if s = 0 then e₀ else side) E ρ o ε (3 * sc.n * Real.log sc.Y) U δ →
    ∃ s : HasLocalProductExpansion w sc h η (fun α => WeightSystem.indicatorBelow (hPSpec5 f α)) (fun _ : Setup3 m r Λ ⊕ InteriorBandIndex m r Λ => 2 ^ side)
        (stageDegreeBound2 h η m f (fun s => if s = 0 then e₀ else side) E + h / N) (Θ ^ 2)
        (o + sc.T ^ (-(19 / 20 : ℝ))) (2 * ε + PrimePowerApproximation.lowDigitSum sc 5),
      PrimePowerApproximation.UniformStackApproximation sc (fun α => (WeightSystem.indicatorBelow (hPSpec5 f α)).toBoundedStep h η) s.y (3 * sc.n * Real.log sc.Y)
        (U - 10 * Real.log sc.T) (2 * δ + PrimePowerApproximation.lowDigitSum sc 5) := by
  obtain ⟨ceThreshold, hIntervalSpec⟩ := WeightedStepFiberCompatibility.good_modulus_of_ratio_le_four hH
  refine ⟨max ceThreshold 20, fun ce hce => ?_⟩
  obtain ⟨cS, hSharedIntervalSpec⟩ := hIntervalSpec ce (le_trans (le_max_left _ _) hce)
  clear hIntervalSpec
  have hTwentyLeCe : 20 ≤ ce := le_trans (le_max_right _ _) hce
  refine ⟨max cS (3000 + 2000 * (30 + 20000 * (cS + 30))), fun c hc => ?_⟩
  have hCombinedBoundLeC : 3000 + 2000 * (30 + 20000 * (cS + 30)) ≤ c := le_trans (le_max_right _ _) hc
  have hCSLeC : cS ≤ c := le_trans (le_max_left _ _) hc
  have hScaledExponentLeC : 2000 * (30 + 20000 * (cS + 30)) ≤ c := le_trans (Nat.le_add_left _ _) hCombinedBoundLeC
  have hThreeThousandLeC : 3000 ≤ c := le_trans (Nat.le_add_right _ _) hCombinedBoundLeC
  clear hc hCombinedBoundLeC
  intro Θ B x w sc h η n m r Λ _ _ _ f e₀ side N E ρ o ε U δ hProdCompat _hn hEnergy hROne hrm hMN2 hFSize hfm hN hTBound
    he₀ hNValid hValidAux hScale13 hE8 hD hρ hε0 hEpsBound7 hUBound5 hUScale hδ hUnitNondegenerate hParamSix hDirLatticeFormula
  obtain ⟨S, hA⟩ := hDirLatticeFormula
  have hOneLeT : (1 : ℝ) ≤ sc.T := by linarith [sc.hundred_le_T]
  have hTPos : (0 : ℝ) < sc.T := by linarith
  have hLogTNonneg : 0 ≤ Real.log sc.T := Real.log_nonneg hOneLeT
  have hΘ : (100 : ℝ) ≤ Θ := hEnergy.ge
  have hOneLeTheta : (1 : ℝ) ≤ Θ := by linarith
  have hThetaPowLeT : Θ ^ c ≤ sc.T := hEnergy.pow_le
  have hThetaLeT : Θ ≤ sc.T := (le_self_pow₀ hOneLeTheta (ne_of_gt (lt_of_lt_of_le (by norm_num) hThreeThousandLeC))).trans hThetaPowLeT
  have hThetaSqLeT : Θ ^ 2 ≤ sc.T := (pow_le_pow_right₀ hOneLeTheta (le_trans (by norm_num) hThreeThousandLeC)).trans hThetaPowLeT
  have hHundredPowLeT : ∀ k : ℕ, k ≤ c → (100 : ℝ) ^ k ≤ sc.T := fun k hk =>
    ((pow_le_pow_left₀ (by norm_num) hΘ k).trans (pow_le_pow_right₀ hOneLeTheta hk)).trans hThetaPowLeT
  have hTenPowNineLeT : (10 : ℝ) ^ 9 ≤ sc.T := le_trans (by norm_num) (hHundredPowLeT 5 (le_trans (by norm_num) hThreeThousandLeC))
  have hTwoPowTwentyLeT : (2 : ℝ) ^ 20 ≤ sc.T := le_trans (by norm_num) (hHundredPowLeT 5 (le_trans (by norm_num) hThreeThousandLeC))
  have hTenPowFiveThousandLeT : (10 : ℝ) ^ 5000 ≤ sc.T := by
    have h5 := hHundredPowLeT 2500 (le_trans (by norm_num) hThreeThousandLeC)
    rwa [show (100 : ℝ) ^ 2500 = 10 ^ 5000 by rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_mul]] at h5
  have hh : sc.T ^ 9 ≤ h := (pow_le_pow_right₀ hOneLeT (le_trans (by norm_num) hThreeThousandLeC)).trans hProdCompat.hPowLeH
  have hOneLeH : (1 : ℝ) ≤ h := (one_le_pow₀ hOneLeT).trans hh
  have hN1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hOneLeTheta) hN
  have hNLeT : (N : ℝ) ≤ sc.T := by
    refine hTBound.trans ?_
    calc sc.T ^ (1 / 2000 : ℝ) ≤ sc.T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeT (by norm_num)
      _ = sc.T := Real.rpow_one _
  have hCSCastNonneg : (0 : ℝ) ≤ cS := Nat.cast_nonneg _
  obtain ⟨hKu, hUSpec⟩ := count_and_theta_le_rpow (K := 30 + 20000 * (cS + 30)) hΘ hThetaPowLeT hScaledExponentLeC (le_trans (by norm_num) (Nat.le_add_right 30 _))
  clear hScaledExponentLeC
  have hK' : 30 + 20000 * ((cS : ℝ) + 30) ≤ sc.T ^ (1 / 2000 : ℝ) := by exact_mod_cast hKu
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = sc.T ^ (1 / 2000 : ℝ) := ⟨_, rfl⟩
  rw [← hu] at hK' hUSpec
  have hu1 : (1 : ℝ) ≤ u := hOneLeTheta.trans hUSpec
  have hu0 : (0 : ℝ) < u := by linarith
  have hu2 : sc.T ^ (1 / 1000 : ℝ) = u ^ 2 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
    norm_num
  have hLogTLeScaledU : Real.log sc.T ≤ 2000 * u := by
    have e : Real.log u = 1 / 2000 * Real.log sc.T := by rw [hu, Real.log_rpow hTPos]
    have := Real.log_le_sub_one_of_pos hu0
    linarith
  have hTwoUSqLeT : 2 * u ^ 2 ≤ sc.T := by
    have e : u ^ 2000 = sc.T := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]
      norm_num
    calc 2 * u ^ 2 ≤ u ^ 1998 * u ^ 2 := by
          gcongr
          exact (show (2 : ℝ) ≤ u by linarith).trans (le_self_pow₀ hu1 (by norm_num))
      _ = u ^ 2000 := by rw [← pow_add]
      _ = sc.T := e
  have hNLogYLeTheta : (sc.n : ℝ) * Real.log sc.Y ≤ Θ := hEnergy.hSymm
  have hW : 3 * Θ + ((cS : ℝ) + 30) * Real.log sc.T ≤ U := by
    have h1 : ((cS : ℝ) + 30) * Real.log sc.T ≤ ((cS : ℝ) + 30) * (2000 * u) :=
      mul_le_mul_of_nonneg_left hLogTLeScaledU (by linarith)
    have h2 : u * (30 + 20000 * ((cS : ℝ) + 30)) ≤ u * u := mul_le_mul_of_nonneg_left hK' hu0.le
    rw [hu2] at hUnitNondegenerate
    linarith
  have hUT : U ≤ sc.T / 4 := by
    rw [hu2] at hParamSix
    linarith
  have hLowDigitDef : PrimePowerApproximation.isAdmissible2 sc := by
    unfold PrimePowerApproximation.isAdmissible2
    refine ⟨hTenPowFiveThousandLeT, ?_, ?_⟩
    · rw [hu2]
      linarith [hNLogYLeTheta, hUSpec, mul_le_mul_of_nonneg_left hu1 hu0.le]
    · rw [hProdCompat.eEq]
      have e : sc.T ^ (-20 : ℝ) = (sc.T ^ 20)⁻¹ := by
        rw [Real.rpow_neg hTPos.le]
        norm_cast
      rw [e]
      exact inv_anti₀ (by positivity) (pow_le_pow_right₀ hOneLeT hTwentyLeCe)
  clear hTenPowFiveThousandLeT
  have hSup := hSharedIntervalSpec c hCSLeC B x w sc h η 0 0 0
    (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) (sc.T / 4) hProdCompat hLowDigitDef hEnergy.hEtaPos7
    (by linarith [hEnergy.scaleEta_pos_le_one]) le_rfl
    (by simp only [Int.cast_zero, sub_self, zero_mul, Real.exp_zero]; norm_num)
    (by simp only [Int.cast_zero, zero_mul, neg_zero, Real.exp_zero]; exact hOneLeT)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero, mul_one]; exact hProdCompat.hLowScale)
    (by simp only [Int.cast_zero, zero_mul, Real.exp_zero]; exact hOneLeT)
    (by simp only [sub_self, Int.cast_zero]; exact hTPos.le) (Nat.zero_le _) le_rfl le_rfl
  clear hSharedIntervalSpec
  have hInrFunctionZero : ∀ b : Λ, shiftedWeightSystem m f (splitIndexEquiv hrm (Sum.inr b)) = fun _ _ => 0 := by
    intro b
    funext j k
    simp only [shiftedWeightSystem, WeightSystem.indicatorBelow, shiftedProfile3, splitIndexEquiv, Equiv.coe_fn_mk, Sum.elim_inr, Fin.val_zero]
    have h0 : f b k - m = 0 := Nat.sub_eq_zero_of_le (hfm b k)
    simp [h0]
  have hInrWithinZeroBounds : ∀ b : Λ, (shiftedWeightSystem m f (splitIndexEquiv hrm (Sum.inr b))).withinBounds 0 0 0 := by
    intro b
    rw [hInrFunctionZero b]
    exact ⟨fun _ _ _ _ => le_rfl, fun _ _ => zero_le_one, fun _ _ _ => rfl, fun _ _ h0 => absurd rfl h0⟩
  have hK := card_positive_index_sum (Λ := Λ) hrm
  have hOneLeCardLambda : (1 : ℝ) ≤ Fintype.card Λ := by exact_mod_cast Fintype.card_pos (α := Λ)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
  have hCardLambdaFin : (Fintype.card (Λ × Fin (m + 1)) : ℝ) = Fintype.card Λ * (m + 1) := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hCardSetupSum : (Fintype.card (Setup3 m r Λ ⊕ InteriorBandIndex m r Λ) : ℝ) = Fintype.card Λ * m := by
    rw [hK, Nat.cast_mul]
  have hCardRatioLeFour : (Fintype.card (Λ × Fin (m + 1)) : ℝ) / Fintype.card (Setup3 m r Λ ⊕ InteriorBandIndex m r Λ) ≤ 4 := by
    rw [hCardLambdaFin, hCardSetupSum, div_le_iff₀ (mul_pos (by linarith) (by linarith))]
    have := mul_le_mul_of_nonneg_left (show (m : ℝ) + 1 ≤ 4 * m by linarith) (show (0 : ℝ) ≤ Fintype.card Λ by linarith)
    linarith
  have hSqrtCardRatioLeTwo : Real.sqrt ((Fintype.card (Λ × Fin (m + 1)) : ℝ) / Fintype.card (Setup3 m r Λ ⊕ InteriorBandIndex m r Λ)) ≤ 2 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [hCardRatioLeFour]⟩
  have hSqrtCardProductBound : Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤
      2 * Real.sqrt (Fintype.card (Setup3 m r Λ ⊕ InteriorBandIndex m r Λ)) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hCardLambdaFin, hCardSetupSum]
    have := mul_le_mul_of_nonneg_left (show (m : ℝ) + 1 ≤ 4 * m by linarith) (show (0 : ℝ) ≤ Fintype.card Λ by linarith)
    linarith
  have hM : (Fintype.card (Λ × Fin (m + 1)) : ℝ) ≤ Θ := hEnergy.names
  have hSqrtCardLeThetaTenth : Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ / 10 :=
    Real.sqrt_le_iff.2 ⟨by linarith, by
      have := mul_le_mul_of_nonneg_left hΘ (show (0 : ℝ) ≤ Θ by linarith)
      linarith⟩
  have hRhoSqrtCardLeThetaSqTenth : ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ Θ ^ 2 / 10 := by
    have h0 := Real.sqrt_nonneg (Fintype.card (Λ × Fin (m + 1)) : ℝ)
    linarith [mul_nonneg (sub_nonneg.2 hρ) h0, mul_le_mul_of_nonneg_left hSqrtCardLeThetaTenth (show (0 : ℝ) ≤ Θ by linarith)]
  have hS0 : (0 : ℝ) < 10 ^ 9 * h * sc.T ^ 8 := by positivity
  have hOneLeTPowEight : (1 : ℝ) ≤ sc.T ^ 8 := one_le_pow₀ hOneLeT
  have hScaledHTPowLePowNine : 10 ^ 9 * h * sc.T ^ 8 ≤ (h * sc.T) ^ 9 := by
    have h1 : 10 ^ 9 * h * sc.T ^ 8 ≤ h * sc.T ^ 9 := by
      have : (0 : ℝ) ≤ h * sc.T ^ 8 := by positivity
      linarith [mul_nonneg this (sub_nonneg.2 hTenPowNineLeT)]
    have h2 : h * sc.T ^ 9 ≤ h ^ 9 * sc.T ^ 9 :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ hOneLeH (by norm_num)) (by positivity)
    rw [mul_pow]
    linarith
  have hOneLeHT : (1 : ℝ) ≤ h * sc.T := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeT
  have hOneLeHTEight : (1 : ℝ) ≤ h * sc.T ^ 8 := one_le_mul_of_one_le_of_one_le hOneLeH hOneLeTPowEight
  have hTransferScale : TransferCertificate.ApproxRegime (10 ^ 9 * h * sc.T ^ 8) sc.T (1 / sc.T) := by
    refine ⟨by linarith, hTenPowNineLeT, ?_, ?_, le_rfl, by rw [div_le_one hTPos]; exact hOneLeT, ⟨sc.ω, ?_⟩⟩
    · have : sc.T ≤ sc.T ^ 8 := le_self_pow₀ hOneLeT (by norm_num)
      linarith [mul_nonneg (show (0 : ℝ) ≤ 10 ^ 9 * h - 1 by linarith) (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)]
    · linarith [mul_nonneg (show (0 : ℝ) ≤ 10 ^ 9 * h - 1 by linarith) (show (0 : ℝ) ≤ sc.T ^ 8 by positivity)]
    · calc (10 ^ 9 * h * sc.T ^ 8) ^ 140 ≤ ((h * sc.T) ^ 9) ^ 140 := pow_le_pow_left₀ hS0.le hScaledHTPowLePowNine 140
        _ = (h * sc.T) ^ 1260 := by rw [← pow_mul]
        _ ≤ (h * sc.T) ^ c := pow_le_pow_right₀ hOneLeHT (le_trans (by norm_num) hThreeThousandLeC)
        _ ≤ sc.ω.Λ := hProdCompat.lambdaLe
  have hRhoSqrtCardLeT : ρ * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) ≤ sc.T := by
    have hThetaSqTenthLeT : Θ ^ 2 / 10 ≤ sc.T := (div_le_self (sq_nonneg Θ) (by norm_num)).trans hThetaSqLeT
    exact hRhoSqrtCardLeThetaSqTenth.trans hThetaSqTenthLeT
  have hDataBound2 : (stageDegreeBound2 h η m f (fun s => if s = 0 then e₀ else side) E) ≤ h * sc.T := by
    by_cases h0 : (stageDegreeBound2 h η m f (fun s => if s = 0 then e₀ else side) E) ≤ 0
    · linarith
    · push_neg at h0
      linarith [mul_le_mul_of_nonneg_right hN1 h0.le]
  have hSizeLeScaledHTPow : (stageDegreeBound2 h η m f (fun s => if s = 0 then e₀ else side) E) ≤ 10 ^ 9 * h * sc.T ^ 8 / 10 ^ 9 := by
    have e : 10 ^ 9 * h * sc.T ^ 8 / 10 ^ 9 = h * sc.T ^ 8 := by ring
    rw [e]
    have : sc.T ≤ sc.T ^ 8 := le_self_pow₀ hOneLeT (by norm_num)
    linarith [mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ h by linarith)]
  have hTPowSixLogLeHDivN : sc.T ^ 6 * Real.log (10 ^ 9 * h * sc.T ^ 8) ≤ h / N := by
    have hl : Real.log (10 ^ 9 * h * sc.T ^ 8) ≤ 9 * Θ := by
      calc Real.log (10 ^ 9 * h * sc.T ^ 8) ≤ Real.log ((h * sc.T) ^ 9) := Real.log_le_log hS0 hScaledHTPowLePowNine
        _ = 9 * Real.log (h * sc.T) := by rw [Real.log_pow]; norm_num
        _ ≤ 9 * Θ := by linarith [hEnergy.hT]
    have hNineThetaLeTSq : 9 * Θ ≤ sc.T ^ 2 := by
      linarith [mul_le_mul_of_nonneg_right ((by norm_num : (9 : ℝ) ≤ 100).trans sc.hundred_le_T) hTPos.le]
    have hNCastPos : (0 : ℝ) < N := by linarith
    rw [le_div_iff₀ hNCastPos]
    calc sc.T ^ 6 * Real.log (10 ^ 9 * h * sc.T ^ 8) * N ≤ sc.T ^ 6 * (9 * Θ) * sc.T :=
          mul_le_mul (mul_le_mul_of_nonneg_left hl (by positivity)) hNLeT (by linarith)
            (mul_nonneg (by positivity) (by linarith))
      _ ≤ sc.T ^ 6 * sc.T ^ 2 * sc.T := by gcongr
      _ = sc.T ^ 9 := by ring
      _ ≤ h := hh
  have hInrEqTwoPowEZero : ∀ b : Λ, dyadicModulus m (fun s => if s = 0 then e₀ else side) (splitIndexEquiv hrm (Sum.inr b)) = 2 ^ e₀ := by
    intro b
    simp [dyadicModulus, splitIndexEquiv]
  have hInrLogLeTheta : ∀ b : Λ,
      Real.log (dyadicModulus m (fun s => if s = 0 then e₀ else side) (splitIndexEquiv hrm (Sum.inr b)) : ℝ) ≤ Θ := by
    intro b
    rw [hInrEqTwoPowEZero b]
    push_cast
    rw [Real.log_pow]
    have : (e₀ : ℝ) ≤ side := by exact_mod_cast he₀
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    linarith [mul_le_mul_of_nonneg_right this h2]
  have hn2 : (2 : ℝ) ≤ sc.n := by exact_mod_cast hEnergy.hNBound5
  have hMaxLogBound : max (3 * (sc.n : ℝ) * Real.log sc.Y) (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) +
      30 * Real.log sc.T ≤ U := by
    have hb : ((sc.n : ℝ) + 2) * Real.log sc.Y ≤ 2 * Θ := by
      rcases le_total 0 (Real.log sc.Y) with hY | hY
      · linarith [mul_le_mul_of_nonneg_right hn2 hY]
      · linarith [mul_le_mul_of_nonneg_left hY (show (0 : ℝ) ≤ (sc.n : ℝ) + 2 by linarith)]
    have : max (3 * (sc.n : ℝ) * Real.log sc.Y) (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) ≤
        U - 30 * Real.log sc.T :=
      max_le (by linarith [mul_nonneg hCSCastNonneg hLogTNonneg]) (by linarith [mul_nonneg hCSCastNonneg hLogTNonneg])
    linarith
  have hQ : ∀ b : Λ, ∃ Q : ℕ, 0 < Q ∧
      (dyadicModulus m (fun s => if s = 0 then e₀ else side) (splitIndexEquiv hrm (Sum.inr b)) : ℝ) * sc.T ^ 10 ≤ Q ∧
      max (3 * (sc.n : ℝ) * Real.log sc.Y) (((sc.n : ℝ) + 2) * Real.log sc.Y + cS * Real.log sc.T) ≤
        Real.log Q ∧ Real.log Q ≤ U := fun b =>
    WeightedStepFiberCompatibility.exists_modulus_in_log_window (Nat.one_le_iff_ne_zero.2 (NeZero.ne _)) sc.hundred_le_T
      (by linarith [hInrLogLeTheta b, hW, mul_nonneg hCSCastNonneg hLogTNonneg]) hMaxLogBound
  choose Q₀ hQPos9 hQq hLowerLe2 hLogBigQGap using hQ
  haveI : ∀ b, NeZero (Q₀ b) := fun b => ⟨(hQPos9 b).ne'⟩
  have J₀ : ∀ b : Λ, w.VanishingWeights sc (Q₀ b) (shiftedBoundedStep h η m f (splitIndexEquiv hrm (Sum.inr b))) := fun b =>
    ((hSup _ (hInrWithinZeroBounds b)).1 (Q₀ b) ((le_max_right _ _).trans (hLowerLe2 b)) ((hLogBigQGap b).trans hUT)).some
  have hA' := PrimePowerApproximation.dominates_pushLeft (e := (splitIndexEquiv hrm).symm) S.y hQq
    (fun b => ⟨(le_max_left _ _).trans (hLowerLe2 b), hLogBigQGap b⟩) J₀ hA
  rw [← WeightedStepFiberCompatibility.left_projection_eq_reindexed_push] at hA'
  have hLowFiveNonneg : 0 ≤ PrimePowerApproximation.lowDigitSum sc 5 := Real.rpow_nonneg hTPos.le _
  have hPrimePowerApprox : PrimePowerApproximation.UniformStackApproximation sc (fun i => shiftedBoundedStep h η m f (splitIndexEquiv hrm (Sum.inl i))) (WeightedStepFiberCompatibility.projectLeftFamily (splitIndexEquiv hrm) S.y)
      (3 * sc.n * Real.log sc.Y) (U - 10 * Real.log sc.T) (2 * δ + PrimePowerApproximation.lowDigitSum sc 5) := by
    intro Q _ hQ' hQl J
    obtain ⟨hb, hd⟩ := hA' Q hQ' (fun α => ⟨(hQl α).1, (hQl α).2.trans (by linarith)⟩) J
    refine ⟨hb, fun A X hAX => (hd A X hAX).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))⟩
    linarith [mul_le_mul_of_nonneg_left hSqrtCardRatioLeTwo hδ]
  have hTransferEstimate : TransferCertificate.HasUniformPathApproximation (WeightedStepFiberCompatibility.projectLeftFamily (splitIndexEquiv hrm) S.y) (Θ ^ 2) ((stageDegreeBound2 h η m f (fun s => if s = 0 then e₀ else side) E) + h / N) (o + sc.T ^ (-(19 / 20 : ℝ))) := by
    have hp := pathApprox_push hTransferScale hRhoSqrtCardLeT hSizeLeScaledHTPow (pathApprox_comap (WeightedStepFiberCompatibility.merge_split_box_balanced (splitIndexEquiv hrm)) S.rat)
    refine pathApprox_mono hp ?_ ?_ ?_
    · have : 1 / sc.T ≤ 1 := by rw [div_le_one hTPos]; exact hOneLeT
      linarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 2]
    · gcongr
    · have h2 := two_div_le_neg_rpow hTwoPowTwentyLeT
      rw [show o + 2 * (1 / sc.T) = o + 2 / sc.T by ring]
      exact add_le_add le_rfl h2
  have hStackedTransfer : TransferCertificate.ControlledApprox (WeightedStepFiberCompatibility.projectLeftFamily (splitIndexEquiv hrm) S.y) (StructuralData.stack fun a => (S.ζ (splitIndexEquiv hrm (Sum.inl a))).toStructuralData)
      ((2 * ε + PrimePowerApproximation.lowDigitSum sc 5) * Real.sqrt (Fintype.card (Setup3 m r Λ ⊕ InteriorBandIndex m r Λ))) := by
    have hn := ControlledApprox.push (ControlledApprox.comap2 (WeightedStepFiberCompatibility.merge_split_box_balanced (splitIndexEquiv hrm)) S.controlled_approx_of_same_point)
    intro X hX
    calc dist ((WeightedStepFiberCompatibility.projectLeftFamily (splitIndexEquiv hrm) S.y).Y X)
          ((StructuralData.stack fun a => (S.ζ (splitIndexEquiv hrm (Sum.inl a))).toStructuralData).Y X)
        = dist ((WeightedStepFiberCompatibility.projectLeftFamily (splitIndexEquiv hrm) S.y).Y X)
          ((WeightedStepFiberCompatibility.projectLeftFamily (splitIndexEquiv hrm) (StructuralData.stack fun α => (S.ζ α).toStructuralData)).Y X) := by
          rw [WeightedStepFiberCompatibility.restrict_stack_y_eq_stack_restrict (splitIndexEquiv hrm) _ X hX]
      _ ≤ ε * Real.sqrt (Fintype.card (Λ × Fin (m + 1))) := hn X hX
      _ ≤ (2 * ε + PrimePowerApproximation.lowDigitSum sc 5) * Real.sqrt (Fintype.card (Setup3 m r Λ ⊕ InteriorBandIndex m r Λ)) := by
          have h1 := mul_le_mul_of_nonneg_left hSqrtCardProductBound hε0
          have h2 := mul_nonneg hLowFiveNonneg (Real.sqrt_nonneg (Fintype.card (Setup3 m r Λ ⊕ InteriorBandIndex m r Λ) : ℝ))
          linarith
  let s' : HasLocalProductExpansion w sc h η (fun a => shiftedWeightSystem m f (splitIndexEquiv hrm (Sum.inl a)))
      (fun a => dyadicModulus m (fun s => if s = 0 then e₀ else side) (splitIndexEquiv hrm (Sum.inl a)))
      ((stageDegreeBound2 h η m f (fun s => if s = 0 then e₀ else side) E) + h / N) (Θ ^ 2) (o + sc.T ^ (-(19 / 20 : ℝ))) (2 * ε + PrimePowerApproximation.lowDigitSum sc 5) :=
    ⟨fun a => S.ζ (splitIndexEquiv hrm (Sum.inl a)), fun a => S.good (splitIndexEquiv hrm (Sum.inl a)),
      WeightedStepFiberCompatibility.projectLeftFamily (splitIndexEquiv hrm) S.y, hTransferEstimate, hStackedTransfer⟩
  have hP : (fun a : Setup3 m r Λ ⊕ InteriorBandIndex m r Λ => shiftedWeightSystem m f (splitIndexEquiv hrm (Sum.inl a))) =
      fun α => WeightSystem.indicatorBelow (hPSpec5 f α) := by
    funext a
    rcases a with k | i <;> rfl
  have hq : (fun a : Setup3 m r Λ ⊕ InteriorBandIndex m r Λ =>
      dyadicModulus m (fun s => if s = 0 then e₀ else side) (splitIndexEquiv hrm (Sum.inl a))) = fun _ => 2 ^ side := by
    funext a
    rcases a with ⟨α, hk⟩ | ⟨α, h1, h2⟩
    · have h0 : (α.2 : ℕ) ≠ 0 := by omega
      simp [dyadicModulus, splitIndexEquiv, h0]
    · have h0 : (α.2 : ℕ) ≠ 0 := by omega
      simp [dyadicModulus, splitIndexEquiv, h0]
  exact exists_dominating_expansion_of_eq hP hq s' hPrimePowerApprox

end ZetaTheory.DefectVanishesOn.GridAssembly
