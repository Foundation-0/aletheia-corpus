/- Reading edition
Combines band approximant existence, depth one plateau approximation, stage exponent
growth, and plateau profile conversion to establish the profile family statement.
-/

module
public import P.Zeta.A.AdjustedScalesForShiftedProfiles
public import P.Zeta.I.InitialStageFromIteration
public import P.Zeta.S.StageGrowthForReplicatedProfiles
public import P.Zeta.S.ShiftedGridExpansionTransport
public import P.Zeta.S.ShiftedProfileMassAndWeightBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ZetaTheory.ProfileFamilyConstruction
open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZetaTheory.TransferCertificate ZetaTheory.WeightedStepFiberCompatibility ZetaTheory.MatrixExpBound

theorem each_le_sum_four (P₁ P₂ P₃ P₄ : ℕ) : P₁ ≤ P₁ + P₂ + P₃ + P₄ ∧ P₂ ≤ P₁ + P₂ + P₃ + P₄ ∧
    P₃ ≤ P₁ + P₂ + P₃ + P₄ ∧ P₄ ≤ P₁ + P₂ + P₃ + P₄ := by omega

theorem rpow_mono_exponent_of_one_le {x y z : ℝ} (hx : 1 ≤ x) (h : y ≤ z) : x ^ y ≤ x ^ z :=
  Real.rpow_le_rpow_of_exponent_le hx h

theorem mul_le_rpow_of_two_power_bounds {x u v a b : ℝ} (hx : 1 ≤ x) (hu : u ≤ x ^ a) (hvNonneg : 0 ≤ v) (hWitness : v ≤ x ^ 2)
    (hab : a + 2 ≤ b) : u * v ≤ x ^ b := by
  have hx0 : 0 < x := by linarith
  calc u * v ≤ x ^ a * x ^ (2 : ℝ) := by
        rw [Real.rpow_two]
        exact mul_le_mul hu hWitness hvNonneg (Real.rpow_nonneg hx0.le _)
    _ = x ^ (a + 2) := (Real.rpow_add hx0 _ _).symm
    _ ≤ x ^ b := rpow_mono_exponent_of_one_le hx hab

set_option maxHeartbeats 800000 in
theorem profile_family_of_stage_inputs (hH : BandApproximantExists) (hP : DepthOnePlateauApproximation) (hG : StageExponentGrowth) (hC : PlateauProfileConversion) : profileFamilyStatement := by
  obtain ⟨cP, cp, hcp, hP1⟩ := hP
  obtain ⟨cConst, C₃, hCBound⟩ := hC
  obtain ⟨c₂, cG, hcTwo, hGOne⟩ := exists_nonneg_stage_growth_exponent hG (max C₃ 0)
  obtain ⟨c₂', cAux, -, hGSq⟩ := exists_nonneg_stage_growth_exponent hG 1
  obtain ⟨c₄, hQFourth⟩ := transport_shifted_stage_expansion
  obtain ⟨cQ, hQLower⟩ := exists_adjusted_shifted_scale hH
  obtain ⟨ce, hce⟩ : ∃ ce : ℕ, ce = cP + cConst + cG + cAux + c₄ + cQ + 20 := ⟨_, rfl⟩
  obtain ⟨cS, hcS, hSBound⟩ := hQLower ce (by omega)
  intro β₀ hβ₀ hBetaCp
  obtain ⟨c₁, cr, CC, hc₁, hCrPos, hCTwoLe⟩ := hCBound ce (by omega) β₀ cp hβ₀ hBetaCp hcp
  obtain ⟨CP, hP2⟩ := hP1 ce (by omega) (4 * c₂) (4 * c₂ / Real.log 2) (cG + cS)
    (div_nonneg (by linarith) (Real.log_nonneg (by norm_num)))
  refine ⟨c₁, 2 * max (max CC 0 * (max CP 0 + 2) + 2) 0 + 2, hc₁, ?_⟩
  intro ϑ δ hTheta hδ A
  obtain ⟨K, hK⟩ : ∃ K : ℕ, K = 6 * (⌈A⌉₊ + 1) := ⟨_, rfl⟩
  have hSixLeK : 6 ≤ K := by omega
  have hSixLe2 : (6 : ℝ) ≤ K := by exact_mod_cast hSixLeK
  have hAK : A + 1 ≤ (K : ℝ) := by
    have h1 : A ≤ (⌈A⌉₊ : ℝ) := Nat.le_ceil A
    have h2 : ((⌈A⌉₊ + 1 : ℕ) : ℝ) ≤ K := by exact_mod_cast (by omega : ⌈A⌉₊ + 1 ≤ K)
    push_cast at h2
    linarith
  obtain ⟨A', expB, -, hABound⟩ := hCTwoLe ϑ (K * max c₂' 0 / Real.log 2 + 1) (K * c₂') (cAux + cS) hTheta
  obtain ⟨expA, -, hPBound⟩ := hP2 ϑ (A' + 1) hTheta
  obtain ⟨h₀, hh₀⟩ : ∃ h₀ : ℝ,
      h₀ = max (max expA expB) (max ((K : ℝ) * ((cG + cAux : ℕ) : ℝ) + 1) (2 * A' + 60)) := ⟨_, rfl⟩
  have hExpALe : expA ≤ h₀ := by rw [hh₀]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hExpBLe : expB ≤ h₀ := by rw [hh₀]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hKcLe : (K : ℝ) * ((cG + cAux : ℕ) : ℝ) + 1 ≤ h₀ := by
    rw [hh₀]; exact (le_max_left _ _).trans (le_max_right _ _)
  have hA60Le : 2 * A' + 60 ≤ h₀ := by rw [hh₀]; exact (le_max_right _ _).trans (le_max_right _ _)
  have hOneLeH : 1 ≤ h₀ := (le_add_of_nonneg_left (by positivity)).trans hKcLe
  refine ⟨h₀, by linarith, ?_⟩
  intro a
  obtain ⟨a₁, stepIdx, hAOneBound⟩ := hPBound a
  obtain ⟨aMax, haMax⟩ : ∃ aMax : ℝ, aMax = max (max a a₁) (3 * K) := ⟨_, rfl⟩
  obtain ⟨aBase, auxiliaryOffset, hBaseBound⟩ := hABound aMax
  obtain ⟨a₄, haFour⟩ : ∃ a₄ : ℝ, a₄ = max aBase (3 * K) + 1 := ⟨_, rfl⟩
  obtain ⟨aMid, haM⟩ : ∃ aMid : ℝ, aMid = max a₁ aBase + 2 := ⟨_, rfl⟩
  have hALeM : a ≤ aMax := by rw [haMax]; exact (le_max_left _ _).trans (le_max_left _ _)
  have hA1LeM : a₁ ≤ aMax := by rw [haMax]; exact (le_max_right _ _).trans (le_max_left _ _)
  have hKLeM : 3 * (K : ℝ) ≤ aMax := by rw [haMax]; exact le_max_right _ _
  have hBaseLeA4 : aBase + 1 ≤ a₄ := by rw [haFour]; linarith [le_max_left aBase (3 * (K : ℝ))]
  have hKLeA4 : 3 * (K : ℝ) ≤ a₄ := by rw [haFour]; linarith [le_max_right aBase (3 * (K : ℝ))]
  have hA1LeMax : a₁ + 2 ≤ aMid := by rw [haM]; linarith [le_max_left a₁ aBase]
  have hBaseLeMax : aBase + 2 ≤ aMid := by rw [haM]; linarith [le_max_right a₁ aBase]
  obtain ⟨scaleExponent, hCutDef⟩ : ∃ scaleExponent : ℕ, scaleExponent =
      hcS * (ce + (stepIdx + auxiliaryOffset + c₄) + (cG + cAux) + cS + K + ⌈a⌉₊ + ⌈aMid⌉₊ + ⌈h₀⌉₊ + 1) +
        1000 * (⌈A'⌉₊ + ⌈aMax⌉₊ + cG + cS + 20) + 1000 * (⌈a₄⌉₊ + cAux + cS + 3 * K + 20) +
        c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1) := ⟨_, rfl⟩
  obtain ⟨hFirstPart, hFirst8, hSecond2, hThird3⟩ := hCutDef ▸ each_le_sum_four
    (hcS * (ce + (stepIdx + auxiliaryOffset + c₄) + (cG + cAux) + cS + K + ⌈a⌉₊ + ⌈aMid⌉₊ + ⌈h₀⌉₊ + 1))
    (1000 * (⌈A'⌉₊ + ⌈aMax⌉₊ + cG + cS + 20)) (1000 * (⌈a₄⌉₊ + cAux + cS + 3 * K + 20))
    (c₄ * (⌈A⌉₊ + ⌈a₄⌉₊ + ce + cS + 1))
  refine ⟨3 * a₄ + 10, scaleExponent, ?_⟩
  intro B
  obtain ⟨x₁, hx₁⟩ := hAOneBound B
  obtain ⟨x₂, hx₂⟩ := hBaseBound B
  obtain ⟨x₃, hx₃⟩ := hSBound (stepIdx + auxiliaryOffset + c₄) (cG + cAux) K (by omega) ϑ h₀ a aMid hTheta hKcLe scaleExponent hFirstPart B
  obtain ⟨x₄, hxFourBound⟩ := exists_initial_stage_of_iteration C₃ c₂ cG cS hGOne CP ϑ A' aMax h₀ scaleExponent hTheta (by linarith) hA60Le hFirst8 B
  obtain ⟨hCmpWit, hCPBound⟩ := exponent_budget_le_n_log_sq c₂ CP ϑ hTheta
  obtain ⟨x₅, hxFiveBound⟩ := apply_stage_growth_to_replicated c₂' cAux cS hGSq ϑ A a₄ (2 * max CC 0) K scaleExponent hTheta hSixLeK hAK hKLeA4 hSecond2 B
  obtain ⟨x₆, hxSixBound⟩ := hQFourth A a₄ ce cS scaleExponent (by omega) hThird3 B
  obtain ⟨x₈, hX8⟩ := eventually_twice_n_log_cube_le_sq
  obtain ⟨x₇, hX7⟩ := shifted_profile_weight_bound (max CC 0 * (max CP 0 + 2) + 2) δ ϑ β₀ B hδ hTheta hβ₀ hBetaCp
  refine ⟨max (max (max x₁ x₂) (max x₃ x₄)) (max (max hCmpWit x₅) (max x₆ (max x₇ (max x₈ 100)))), ?_⟩
  intro x hx η hη₁ hη₂ n hn₁ hn₂
  simp only [max_le_iff] at hx
  obtain ⟨⟨⟨hx1, hx2⟩, hx3, hxBound⟩, ⟨hxLarge, hx5⟩, hx6, hxAux, hx8, hHundredBound⟩ := hx
  have hOneLeX : (1 : ℝ) ≤ x := by linarith only [hHundredBound]
  have hx0 : (0 : ℝ) < x := by linarith only [hHundredBound]
  have hOneLeLog : 1 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; linarith only [Real.exp_one_lt_d9, hHundredBound]
  have hEtaPos : 0 < η := lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) hη₁
  have hEtaSmall : η ≤ 1 / 100 := by
    have h1 : x ^ (-h₀) ≤ x ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hOneLeX (by linarith only [hOneLeH])
    have h2 : x ^ (-1 : ℝ) ≤ 1 / 100 := by
      rw [Real.rpow_neg_one, one_div]; exact inv_anti₀ (by norm_num) hHundredBound
    linarith only [hη₂, h1, h2]
  have hOneLeN : (1 : ℝ) ≤ n := (Real.one_le_rpow hOneLeX hTheta.le).trans hn₁
  have hn1 : 1 ≤ n := by exact_mod_cast hOneLeN
  have hnx : (n : ℝ) ≤ x := hn₂.trans (by
    simpa using Real.rpow_le_rpow_of_exponent_le hOneLeX (by norm_num : (0.95 : ℝ) ≤ 1))
  have hn2 : (n : ℝ) + 1 ≤ x ^ 2 := by
    have : x + 1 ≤ x ^ 2 := by nlinarith only [hHundredBound]
    linarith only [this, hnx]
  have hEtaLeA : η ≤ x ^ (-expA) := hη₂.trans (Real.rpow_le_rpow_of_exponent_le hOneLeX (by linarith only [hExpALe]))
  have hEtaLeB : η ≤ x ^ (-expB) := hη₂.trans (Real.rpow_le_rpow_of_exponent_le hOneLeX (by linarith only [hExpBLe]))
  have hEtaLower : x ^ (-aMax) ≤ η := (Real.rpow_le_rpow_of_exponent_le hOneLeX (by linarith only [hALeM])).trans hη₁
  obtain ⟨m, Λ, instFintype, instDecidableEq, iN, f, G, e₀, hExpFactor, hmn, hAux2, hPl, hfm, hΛ, hFBound, hGBound, he₀, hPBound3⟩ :=
    hx₁ x hx1 η hη₁ hEtaLeA n hn₁ hn₂
  obtain ⟨G', hG'⟩ : ∃ G' : ℕ, G' = ⌈(K : ℝ) * max c₂' 0 / Real.log 2 * Real.log x⌉₊ := ⟨_, rfl⟩
  have hNz2 : 0 ≤ (K : ℝ) * max c₂' 0 / Real.log 2 * Real.log x :=
    mul_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _) (le_max_right _ _))
      (Real.log_nonneg (by norm_num))) (by linarith only [hOneLeLog])
  have hGCeil : (K : ℝ) * max c₂' 0 / Real.log 2 * Real.log x ≤ G' := by rw [hG']; exact Nat.le_ceil _
  have hGLe : (G' : ℝ) ≤ ((K : ℝ) * max c₂' 0 / Real.log 2 + 1) * Real.log x := by
    have := Nat.ceil_lt_add_one hNz2
    rw [hG']; linarith only [this, hOneLeLog]
  have hCardLambda : (Fintype.card Λ : ℝ) ≤ x ^ aMax := hΛ.trans (Real.rpow_le_rpow_of_exponent_le hOneLeX hA1LeM)
  have hEstimate := hCPBound x hxLarge n hn₁ hn₂ m G e₀ hmn hGBound he₀
  obtain ⟨side, hs1, hSqrtLe, r, N, M', g, k₀, offset, hrLower2, hrn, hN, hM', hNM, hgr, hNatDeg, hk₀, hKBound, hMain, hMass,
    heAux15, hBound23⟩ := hx₂ x hx2 η hEtaLower hEtaLeB n hn₁ hn₂ m Λ f e₀ G G' hExpFactor hmn hCardLambda hAux2 hPl hfm hEstimate hGLe
  have hr1 : 1 ≤ r := by
    have h0 : (0 : ℝ) < r := lt_of_lt_of_le (mul_pos hCrPos (by linarith only [hOneLeN])) hrLower2
    have hRPos : 0 < r := by exact_mod_cast h0
    omega
  have hOffsetLe : (offset : ℝ) ≤ x ^ 2 := by
    have h1 : (offset : ℝ) ≤ ((offset + (G' + 1) * r : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ _
    linarith only [h1, heAux15, hX8 x hx8 n hn₂]
  have hStep := shifted_admissible_and_average_mass β₀ η n r N g k₀ hrn hgr hMain
  have hNMLe : ((N * M' : ℕ) : ℝ) ≤ x ^ a₄ :=
    hNM.trans (Real.rpow_le_rpow_of_exponent_le hOneLeX (by linarith only [hBaseLeA4]))
  refine ⟨N, M', fun t k => g t (k + k₀), hN, hM', ?_, hStep.1, by rw [hStep.2]; exact hMass, ?_⟩
  · have h1 : ((N * n * M' : ℕ) : ℝ) = ((N * M' : ℕ) : ℝ) * n := by push_cast; ring
    rw [h1]
    exact mul_le_rpow_of_two_power_bounds hOneLeX hNM (Nat.cast_nonneg _) (by linarith only  [hn2])
      (by linarith only [hBaseLeA4, hKLeA4, hSixLe2])
  · intro q _ hqProp hqBound w sc h hS J
    obtain ⟨sc', hn', hT', hY', heBound, hScaleOk, hSE, hxScale, hYBound, hTY, hYUpper, hScaleBound, hSup, hFEstimate⟩ :=
      hx₃ x hx3 η hη₁ hη₂ n hn₁ hn₂ w sc h hS k₀ hk₀ hKBound
    have hXPowLeT : x ^ scaleExponent ≤ sc'.T := by rw [hT']; exact hxScale
    have hLogYPos : 0 < Real.log sc'.Y := by rw [hY']; exact hYBound
    have hLogTY : Real.log sc'.T ≤ Real.log sc'.Y := by rw [hT', hY']; exact hTY
    have hYB' : Real.log sc'.Y ≤ B * Real.log x := by rw [hY']; exact hYUpper
    obtain ⟨hPLower4, hPUpper⟩ := hPBound3 w sc' (h * Real.exp (-(k₀ * η))) (hSE stepIdx (by omega)) hn'
    have hNFourLe : (n : ℝ) ^ 4 ≤ x ^ K :=
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hnx 4).trans (pow_le_pow_right₀ hOneLeX (by omega))
    have hCardLe : ((Fintype.card Λ * (m + 1) : ℕ) : ℝ) ≤ x ^ aMid := by
      push_cast
      have hm : (m : ℝ) ≤ n := by exact_mod_cast hmn
      exact mul_le_rpow_of_two_power_bounds hOneLeX hΛ (by positivity) (by linarith only [hm, hn2]) (by linarith only [hA1LeMax])
    have hCGStep := hScaleBound cG (by omega) _ le_rfl hNFourLe _ hCardLe
    obtain ⟨E₁, ρ₁, o1, ε₁, U₁, δ₁, hErrorNonneg, hE1LogBound, hE1LeNCube, hRho2, hU₁, hε₁, ho₁, hδ₁, hTail3⟩ :=
      hxFourBound x hxBound η hEtaPos hη₂ n hn₁ hn₂ w sc' _ hn' hXPowLeT hLogYPos hLogTY hYB' hSup m Λ f G e₀ side hmn hAux2 hfm hCardLambda
        hFBound hGBound he₀ hPLower4 hs1 hSqrtLe hCGStep hPUpper
    obtain ⟨cWit, hCSpec3⟩ := hBound23 w sc' (h * Real.exp (-(k₀ * η))) E₁ ρ₁ o1 ε₁
      (3 * sc'.n * Real.log sc'.Y) U₁ δ₁ (hSE auxiliaryOffset (by omega)) hn'
    obtain ⟨S₂⟩ := hCSpec3 hErrorNonneg hE1LeNCube hRho2 rfl hU₁ hε₁ ho₁ hδ₁ hTail3
    have hL : 0 ≤ (n : ℝ) ^ 2 * Real.log n := mul_nonneg (by positivity) (Real.log_nonneg hOneLeN)
    have hCCNonneg : 0 ≤ max CC 0 := le_max_right _ _
    have hCPNonneg : 0 ≤ max CP 0 := le_max_right _ _
    have hS0 : 0 ≤ E₁ + n ^ 2 * Real.log n := by linarith only [hErrorNonneg, hL]
    have hLogLeN : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by linarith only [hOneLeN])).trans (by linarith only [])
    have hNSqLog : (n : ℝ) ^ 2 * Real.log n ≤ n ^ 3 := by
      have := mul_le_mul_of_nonneg_left hLogLeN (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 2)
      calc (n : ℝ) ^ 2 * Real.log n ≤ (n : ℝ) ^ 2 * n := this
        _ = (n : ℝ) ^ 3 := by ring
    have hCCBound : CC * (E₁ + n ^ 2 * Real.log n) ≤ 2 * max CC 0 * n ^ 3 :=
      calc CC * (E₁ + n ^ 2 * Real.log n) ≤ max CC 0 * (E₁ + n ^ 2 * Real.log n) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
        _ ≤ max CC 0 * (2 * n ^ 3) := mul_le_mul_of_nonneg_left (by linarith only [hE1LeNCube, hNSqLog]) hCCNonneg
        _ = 2 * max CC 0 * n ^ 3 := by ring
    have hCardProdLe : ((Fintype.card (Fin N × Fin M') * (r + 1) : ℕ) : ℝ) ≤ x ^ aMid := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      have hr : (r : ℝ) ≤ n := by exact_mod_cast hrn
      have h1 : ((N * M' * (r + 1) : ℕ) : ℝ) = ((N * M' : ℕ) : ℝ) * ((r : ℝ) + 1) := by push_cast; ring
      rw [h1]
      exact mul_le_rpow_of_two_power_bounds hOneLeX hNM (by positivity) (by linarith only [hr, hn2]) (by linarith only [hBaseLeMax])
    have hBStep := hScaleBound cAux (by omega) _ hNFourLe le_rfl _ hCardProdLe
    obtain ⟨updatedFamily, E, ρ, o, ε, hDyadicLower, hDyadicUpper, hENonneg, hEBound, hAuxE, hRhoPos, hRho, hONonneg, hOBound, hε0, hEpsBound, ⟨S₃⟩⟩ :=
      hxFiveBound x hx5 η hEtaPos n hn₁ hn₂ w sc' _ hn' hXPowLeT hLogYPos hLogTY hYB' hSup q hqProp hqBound r N M' g offset G' _ hrn hN hM'
        hNatDeg hgr hNMLe heAux15 hGCeil cWit hCCBound hBStep S₂
    have hOneLe10 : 1 ≤ scaleExponent := by omega
    have hHundredLeT : (100 : ℝ) ≤ sc.T := by
      have := pow_le_pow_right₀ hOneLeX hOneLe10
      rw [pow_one] at this; linarith only [this, hS.hundred_le_T, hHundredBound]
    have hHPos : 0 < h := lt_of_lt_of_le (pow_pos (by linarith only [hHundredLeT]) _) hS.hPowLeH
    have hMainStep := hxSixBound x hx6 η hEtaPos hEtaSmall n hn1 hn₂ w sc sc' h k₀ hS hk₀ hKBound hn' hT' hY' heBound hScaleOk
      (hSE c₄ (by omega)) hSup hFEstimate q hqProp hqBound r N M' g offset updatedFamily cAux E ρ o ε _ _ hr1 hrn hN hM' hOffsetLe hNMLe hNatDeg
      hgr (by rw [← hT']; exact cWit) (by rw [← hT']; exact hDyadicLower) (by rw [← hT']; exact hDyadicUpper) hENonneg hAuxE hRhoPos hRho hONonneg
      (by rw [← hT']; exact hOBound) hε0 hEpsBound le_rfl le_rfl S₃ J
    have hCCLe : CC * (E₁ + n ^ 2 * Real.log n) ≤
        max CC 0 * ((max CP 0 + 1) * (n ^ 2 * Real.log n) + 1) :=
      calc CC * (E₁ + n ^ 2 * Real.log n) ≤ max CC 0 * (E₁ + n ^ 2 * Real.log n) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hS0
        _ ≤ max CC 0 * ((max CP 0 + 1) * (n ^ 2 * Real.log n) + 1) :=
            mul_le_mul_of_nonneg_left (by linarith only [hE1LogBound]) hCCNonneg
    have hMaxLe : max (CC * (E₁ + n ^ 2 * Real.log n)) 0 ≤
        max CC 0 * ((max CP 0 + 1) * (n ^ 2 * Real.log n) + 1) :=
      max_le hCCLe (mul_nonneg hCCNonneg (add_nonneg (mul_nonneg (by linarith only [hCPNonneg]) hL) zero_le_one))
    have hELe : E ≤ (max CC 0 * (max CP 0 + 2) + 2) * n ^ 2 * Real.log n + (max CC 0 * (max CP 0 + 2) + 2) := by
      linarith only [hEBound, hMaxLe, mul_nonneg hCCNonneg hL, mul_nonneg hCCNonneg hCPNonneg, hL, hCCNonneg]
    have hnum := hX7 x hxAux η hEtaPos hEtaSmall n hn₁ hn₂ sc.T h q r N M' g k₀ offset updatedFamily E hHundredLeT (hTY.trans hYUpper) hHPos
      hk₀ hKBound hrn hN hM' hgr hMain hqProp (by rw [← hT']; exact hDyadicUpper) hELe
    exact fun X hX => Setup2.PathApproximation.mono w (hMainStep X hX) le_rfl hnum le_rfl

end ZetaTheory.ProfileFamilyConstruction
