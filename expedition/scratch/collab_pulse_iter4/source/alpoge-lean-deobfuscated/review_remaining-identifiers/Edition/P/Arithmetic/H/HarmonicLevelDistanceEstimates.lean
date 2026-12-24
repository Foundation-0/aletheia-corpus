/- Reading edition
Proves harmonicLevelEstimate, bounding dist of normalized fiberInterpInt to q σ by 3 *
lo η l * (inductionError t + t⁻¹ ^ 8) via CAT(0) distance, pairing, and scale bounds.
-/

import P.Arithmetic.L.LevelInductionApproximationFramework

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticCore.E.PrimeLifting
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone
open AuxiliaryTheory.PrimeCoordinates.LevelStepLifting (negatedNodeIndex)

namespace harmonicLevelEstimate

section Cone
variable {X : Type*} [MetricSpace X] [MetricCone X]

theorem norm_le_norm_add_dist (x y : X) : norm2 x ≤ norm2 y + dist x y := by
  unfold norm2
  linarith [dist_triangle x y 0]

variable [CompleteCATZeroSpace X]

theorem dist_sq_smul_box_le (h q V : X) (W : ℝ≥0) :
    dist h (W • q ⊞₂ V) ^ 2 ≤ dist h V ^ 2 - 2 * W * pairing2 h q + W ^ 2 * norm2 q ^ 2 + 2 * W * pairing2 q V := by
  have h₁ := inner_add_le_inner_box h (W • q) V
  rw [inner_smul_right2] at h₁
  have h₂ := normOf_box_sq (W • q) V
  rw [normOf_smul, inner_smul_left2, mul_pow] at h₂
  rw [dist_sq_eq_norm_sq_sub_inner, dist_sq_eq_norm_sq_sub_inner, h₂]
  linarith

theorem norm_box_le_two_mul_of_norm_eq (x y : X) {ν : ℝ} (hν : 0 ≤ ν) (hx : norm2 x = ν) (hy : norm2 y = ν) : norm2 (x ⊞₂ y) ≤ 2 * ν := by
  have h₁ := normOf_box_sq x y
  have h₂ := (le_abs_self _).trans (abs_inner_le_norm_mul_norm x y)
  rw [hx, hy] at h₁ h₂
  nlinarith [normOf_nonneg (x ⊞₂ y)]

end Cone

theorem le_of_sq_le_sq_nonneg {x y : ℝ} (hy : 0 ≤ y) (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  nlinarith

theorem scale_parameter_bounds {t u L K : ℝ} (ht : 10 ^ 6 ≤ t) (htu : t * u = 1) (hK : t ^ 7 ≤ K) (hK' : K ≤ t ^ 7 + 1)
    (hL : t ^ 20 / 2 ≤ L) : 0 < u ∧ u ≤ 1 ∧ 1 ≤ K * u ^ 7 ∧ 10 ^ 6 ≤ K ∧ 44 * K ≤ L * u ^ 3 ∧ 44 * K ≤ L * u := by
  have hOneLeT : (1 : ℝ) ≤ t := by linarith
  have hu0 : 0 < u := by nlinarith
  have hu1 : u ≤ 1 := by nlinarith
  have h7 : t ≤ t ^ 7 := by simpa using pow_le_pow_right₀ hOneLeT (show 1 ≤ 7 by norm_num)
  have htLePowTen : t ≤ t ^ 10 := by simpa using pow_le_pow_right₀ hOneLeT (show 1 ≤ 10 by norm_num)
  have hKu : 1 ≤ K * u ^ 7 := by
    have := mul_le_mul_of_nonneg_right hK (pow_nonneg hu0.le 7)
    rwa [← mul_pow, htu, one_pow] at this
  have hKLeLUCube : 44 * K ≤ L * u ^ 3 := by
    have e : t ^ 20 * u ^ 3 = t ^ 7 * t ^ 10 := by
      rw [show t ^ 20 = t ^ 7 * t ^ 10 * t ^ 3 by ring, mul_assoc, ← mul_pow, htu, one_pow, mul_one]
    have := mul_le_mul_of_nonneg_right hL (pow_nonneg hu0.le 3)
    have hSeventhPowerBound : 88 * t ^ 7 ≤ t ^ 7 * t ^ 10 / 2 := by nlinarith
    nlinarith
  have hu3 : u ^ 3 ≤ u := by nlinarith [pow_pos hu0 2]
  have hLNonneg5 : 0 ≤ L := by nlinarith [pow_pos hu0 3]
  exact ⟨hu0, hu1, hKu, by linarith, hKLeLUCube, hKLeLUCube.trans (mul_le_mul_of_nonneg_left hu3 hLNonneg5)⟩

theorem weighted_pairing_lower_bound {u L K ν D μ S gamma2 weightedPairing normValue2 : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) (hK : 10 ^ 6 ≤ K)
    (hM3 : 44 * K ≤ L * u ^ 3) (hM : 44 * K ≤ L * u) (hNuLower : L * u / 2 ≤ ν) (hNuLeL : ν ≤ L) (hD0 : 0 ≤ D)
    (hD : D ≤ 2 * (L * u) ^ 2) (hμ : ν - 3 * u ≤ μ) (hS : (2 + K / 2) * ν - (K + 2) * (6 * u) ≤ S)
    (hγ : μ * (S - D / (ν - 1)) ≤ gamma2) (hq : gamma2 - weightedPairing ≤ normValue2 * (3 * u)) (hNormUpper2 : normValue2 ≤ (2 + K / 2) * ν) :
    (2 + K / 2) * ν ^ 2 - D - L ^ 2 * u ^ 4 ≤ weightedPairing := by
  set M := L * u with hMDef
  set δ := D / (ν - 1) with hδ
  have hTwoLeNu : 2 ≤ ν := by nlinarith
  have hNuDeltaEq : ν * δ = D + δ := by
    rw [hδ]
    field_simp [show ν - 1 ≠ 0 by linarith]
    ring
  have hDeltaNonneg : 0 ≤ δ := div_nonneg hD0 (by linarith)
  have hDeltaLeEightM : δ ≤ 8 * M := by
    rw [hδ, div_le_iff₀ (by linarith)]
    nlinarith
  set k := 2 + K / 2 with hk
  set B := k * ν - (K + 2) * (6 * u) - δ with hB
  have hB0 : 0 ≤ B := by
    have h1 : K * M / 4 ≤ k * ν := by nlinarith
    have h2 : (K + 2) * (6 * u) ≤ 18 * K := by nlinarith
    nlinarith
  have hBLeKNu : B ≤ k * ν := by nlinarith
  have hμ0 : 0 ≤ μ := by nlinarith
  have e1 : μ * B ≤ gamma2 := le_trans (mul_le_mul_of_nonneg_left (by linarith) hμ0) hγ
  have e2 : (ν - 3 * u) * B ≤ μ * B := mul_le_mul_of_nonneg_right hμ hB0
  have hScaledBound9 : 3 * u * B ≤ 3 * u * (k * ν) := mul_le_mul_of_nonneg_left hBLeKNu (by linarith)
  have hScaledNormLe : normValue2 * (3 * u) ≤ k * ν * (3 * u) := mul_le_mul_of_nonneg_right hNormUpper2 (by linarith)
  have hKTermLe : (K + 2) * (6 * u) * ν ≤ (K + 2) * (6 * u) * L := mul_le_mul_of_nonneg_left hNuLeL (by positivity)
  have hkTermLe : 6 * u * k * ν ≤ 6 * u * k * L := mul_le_mul_of_nonneg_left hNuLeL (by positivity)
  have hKMLeLUCubeM : 44 * K * M ≤ L * u ^ 3 * M := mul_le_mul_of_nonneg_right hM3 (by linarith)
  have hLUCubeMEq : L * u ^ 3 * M = L ^ 2 * u ^ 4 := by rw [hMDef]; ring
  have hSumLeKM : (K + 2) * (6 * u) * L + 8 * M + 6 * u * k * L ≤ 44 * K * M := by
    rw [hk, hMDef]
    nlinarith [mul_pos hu0 (show 0 < L by nlinarith)]
  have expand : (ν - 3 * u) * B = k * ν ^ 2 - (K + 2) * (6 * u) * ν - (D + δ) - 3 * u * B := by
    rw [← hNuDeltaEq, hB]; ring
  nlinarith

theorem normalized_error_sum_bound {t u L K A B : ℝ} (ht : 0 < t) (hu : u = t⁻¹) (hKu : 1 ≤ K * u ^ 7) (hK : 0 ≤ K)
    (hL : 0 ≤ L) (hA : A ^ 2 ≤ 2 * (K / 2) * (2 * L ^ 2 * u ^ 4))
    (hB : B ^ 2 ≤ 2 * L ^ 2 * u ^ 2) :
    (2 + K / 2)⁻¹ * (A + B) ≤ 3 * L * (u ^ 5 / √t + u ^ 8) := by
  have hu0 : 0 < u := hu ▸ inv_pos.2 ht
  have hs : (u ^ 5 / √t) ^ 2 = u ^ 11 := by
    rw [div_pow, Real.sq_sqrt ht.le, div_eq_mul_inv, ← hu]; ring
  have hs0 : 0 ≤ u ^ 5 / √t := by positivity
  set W := K / 2 with hW
  have hHalfLeWPow : 1 / 2 ≤ W * u ^ 7 := by rw [hW]; linarith
  have hWNonneg : 0 ≤ W := by positivity
  have hA' : A ≤ (2 + W) * (3 * L * (u ^ 5 / √t)) := by
    refine le_of_sq_le_sq_nonneg (by positivity) (hA.trans ?_)
    rw [mul_pow, mul_pow, hs]
    have h1 : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h2 : 2 * W * (2 * L ^ 2 * u ^ 4) ≤ 9 * L ^ 2 * u ^ 4 * (W * (W * u ^ 7)) := by
      have := mul_le_mul_of_nonneg_left hHalfLeWPow (show 0 ≤ 9 * L ^ 2 * u ^ 4 * W by positivity)
      nlinarith [sq_nonneg L, pow_pos hu0 4]
    have h3 : 9 * L ^ 2 * u ^ 4 * (W * (W * u ^ 7)) = W ^ 2 * (3 * L) ^ 2 * u ^ 11 := by ring
    have h4 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (3 * L) ^ 2 * u ^ 11 by positivity)
    nlinarith
  have hB' : B ≤ (2 + W) * (3 * L * u ^ 8) := by
    refine le_of_sq_le_sq_nonneg (by positivity) (hB.trans ?_)
    have h1 : 1 / 4 ≤ (W * u ^ 7) ^ 2 := by nlinarith
    have h2 : W ^ 2 ≤ (2 + W) ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 9 * L ^ 2 * u ^ 2 by positivity)
    have h4 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ 9 * L ^ 2 * u ^ 16 by positivity)
    nlinarith [sq_nonneg L, pow_pos hu0 2]
  rw [inv_mul_le_iff₀ (by positivity)]
  nlinarith

theorem scale_transfer_props {p n j : ℕ} {t η l : ℝ} (hR : HarmonicBalance p n t η l) (hj : j < n) :
    0 < t⁻¹ ∧ t⁻¹ ≤ 1 / 2 ∧ 1 ≤ (ceilSeventhPower t : ℝ) * t⁻¹ ^ 7 ∧ 10 ^ 6 ≤ (ceilSeventhPower t : ℝ) ∧
    44 * (ceilSeventhPower t : ℝ) ≤ lo η l * t⁻¹ ^ 3 ∧ 44 * (ceilSeventhPower t : ℝ) ≤ lo η l * t⁻¹ ∧ 0 ≤ lo η l ∧
    lo η l * t⁻¹ / 2 ≤ lineNorm η l j ∧ lineNorm η l j ≤ lo η l ∧ 0 ≤ scaleGapProduct η l ∧
    scaleGapProduct η l ≤ lo η l ^ 2 * windowLogWidth η + lo η l ^ 2 * t⁻¹ ^ 4 ∧ scaleGapProduct η l ≤ 2 * (lo η l * t⁻¹) ^ 2 ∧
    windowLogWidth η ≤ t⁻¹ ^ 2 ∧ ceilSeventhPower t + 2 ≤ p := by
  have hWindowBounds : LevelStepLifting.WindowScaleBounds η l := LevelStepLifting.windowScaleBounds_of_lt_quarter hR.par.eta_pos hR.par.eta_lt_quarter (by linarith [hR.par.two_le_l])
  have htPos : (0 : ℝ) < t := by linarith [hR.million_le_t]
  have htu : t * t⁻¹ = 1 := mul_inv_cancel₀ htPos.ne'
  have hPowLeCeil : t ^ 7 ≤ (ceilSeventhPower t : ℝ) := Nat.le_ceil _
  have hCeilLePowAddOne : (ceilSeventhPower t : ℝ) ≤ t ^ 7 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hHalfPowLeLo : t ^ 20 / 2 ≤ lo η l := le_trans (by linarith [hR.pow]) hWindowBounds.lamLower
  obtain ⟨hu0, hu1, hKu, hK, hM3, hM⟩ := scale_parameter_bounds hR.million_le_t htu hPowLeCeil hCeilLePowAddOne hHalfPowLeLo
  have hu2 : t⁻¹ ≤ 1 / 2 := by nlinarith [hR.million_le_t]
  have hw0 : t⁻¹ ^ 2 / 2 ≤ windowLogWidth η := by
    calc t⁻¹ ^ 2 / 2 = η / 2 := by rw [hR.width]
      _ ≤ windowLogWidth η := hWindowBounds.hLowerLe
  have hw1 : windowLogWidth η ≤ t⁻¹ ^ 2 := by
    calc windowLogWidth η ≤ η := hWindowBounds.windowLogWidth_le
      _ = t⁻¹ ^ 2 := hR.width
  have hLNonneg5 : 0 ≤ lo η l := by nlinarith [pow_pos hu0 3]
  have hInvHalfLeSqrt : t⁻¹ / 2 ≤ √((2 * j + 1) * windowLogWidth η) := Real.le_sqrt_of_sq_le (by nlinarith [pow_pos hu0 2])
  have hSqrtLeOne : √((2 * j + 1) * windowLogWidth η) ≤ 1 := by
    refine Real.sqrt_le_iff.2 ⟨zero_le_one, ?_⟩
    have hjn : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
    have hOrderLeTwoT : 2 * (j : ℝ) + 1 ≤ 2 * t := by linarith [hR.order]
    have := mul_le_mul hOrderLeTwoT hw1 (by linarith) (by linarith)
    nlinarith
  have hNuLower : lo η l * t⁻¹ / 2 ≤ lineNorm η l j := by
    have := mul_le_mul_of_nonneg_left hInvHalfLeSqrt hLNonneg5
    rw [lineNorm]
    linarith
  have hNuLeL : lineNorm η l j ≤ lo η l := by
    have := mul_le_mul_of_nonneg_left hSqrtLeOne hLNonneg5
    rw [lineNorm]
    linarith
  have hD0 : 0 ≤ scaleGapProduct η l := by
    have : 0 ≤ upperWindow η l - lo η l := by unfold upperWindow lo; nlinarith [hR.par.eta_pos, hR.par.two_le_l]
    exact mul_nonneg hLNonneg5 this
  have hDUpper : scaleGapProduct η l ≤ lo η l ^ 2 * windowLogWidth η + lo η l ^ 2 * t⁻¹ ^ 4 := by
    have h₁ := mul_le_mul_of_nonneg_left hWindowBounds.len hLNonneg5
    have h₂ : η * windowLogWidth η ≤ t⁻¹ ^ 4 := by
      have e : η * windowLogWidth η = t⁻¹ ^ 2 * windowLogWidth η := congrArg (· * windowLogWidth η) hR.width
      rw [e]
      nlinarith [pow_pos hu0 2]
    have h₃ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg (lo η l))
    rw [scaleGapProduct]
    nlinarith
  have hD : scaleGapProduct η l ≤ 2 * (lo η l * t⁻¹) ^ 2 := by
    have : lo η l ^ 2 * windowLogWidth η ≤ lo η l ^ 2 * t⁻¹ ^ 2 := mul_le_mul_of_nonneg_left hw1 (sq_nonneg _)
    have : lo η l ^ 2 * t⁻¹ ^ 4 ≤ lo η l ^ 2 * t⁻¹ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [pow_pos hu0 2]) (sq_nonneg _)
    nlinarith
  have hKAddTwoLeP : ceilSeventhPower t + 2 ≤ p := by
    have hPowSevenLePowTwenty : t ^ 7 ≤ t ^ 20 := pow_le_pow_right₀ (by linarith [hR.million_le_t]) (by norm_num)
    have h3 : (3 : ℝ) ≤ t ^ 7 := by linarith
    have : (ceilSeventhPower t : ℝ) + 2 ≤ p := by linarith [hR.pow, hR.par.lp]
    exact_mod_cast this
  exact ⟨hu0, hu2, hKu, hK, hM3, hM, hLNonneg5, hNuLower, hNuLeL, hD0, hDUpper, hD, hw1, hKAddTwoLeP⟩

end harmonicLevelEstimate

open harmonicLevelEstimate in
theorem normalized_average_distance : harmonicLevelEstimate := by
  intro hT hH hTailDistBound hSectionProperties hPairing p _ _ baseAmbient n j t η l S E₁ E₂ σ hR hF hj hE
  obtain ⟨hu0, hu2, hKu, hK, hM3, hM, hLNonneg5, hNuLower, hNuLeL, hD0, hDUpper, hD, hw1, hKAddTwoLeP⟩ := scale_transfer_props hR hj
  have htPos : (0 : ℝ) < t := by linarith [hR.million_le_t]
  have hu1 : t⁻¹ ≤ 1 := by linarith
  set ν := lineNorm η l j with hν
  have hTwoLeNu : 2 ≤ ν := by nlinarith
  set q := joinedRays S.T j E₁ E₂ with hq
  have hSection := (hSectionProperties S hR hj hE).1
  obtain ⟨γ, μ, hγ⟩ := hT hR hTwoLeNu hSection
  have hThreeDiv : 3 / t = 3 * t⁻¹ := div_eq_mul_inv _ _
  have hμ : ν - 3 * t⁻¹ ≤ μ := by
    have := norm_le_norm_add_dist (q σ) (γ σ)
    rw [(hSection σ).1, (hγ σ).1, dist_comm] at this
    linarith [(hγ σ).2.1]
  set a : Fin (ceilSeventhPower t + 2) → S.W.M.F := fun v => nodeWeight v • q (negatedNodeIndex _ v) with ha
  have hCoordZero : ∀ v, (a v).firstMoment = 0 := fun v => by
    simp only [ha]
    rw [Filtration2.firstMoment_smul, (hSection _).2.1, mul_zero]
  have hMarginLower : ∀ v : Fin (ceilSeventhPower t + 2),
      (if (v : ℕ) < 2 then ν - 6 * t⁻¹ else ν / 2 - 6 * t⁻¹) ≤ μ - dist (a v) (γ (negatedNodeIndex _ v)) := by
    intro v
    have hGammaAtBranch := hγ (negatedNodeIndex _ v)
    have hqv := (hSection (negatedNodeIndex _ v)).1
    simp only [ha, nodeWeight]
    split_ifs with hvLtTwo
    · rw [one_smul, dist_comm]
      linarith [hGammaAtBranch.2.1]
    · have hh := hH (γ (negatedNodeIndex _ v)) (q (negatedNodeIndex _ v)) (3 / t) ν (by rw [dist_comm]; exact hGammaAtBranch.2.1) (by linarith)
        (by rw [hGammaAtBranch.1]; linarith)
      rw [hqv, hGammaAtBranch.1] at hh
      have : (3 / t) ^ 2 / ν ≤ 6 * t⁻¹ := by
        rw [div_le_iff₀ (by linarith), hThreeDiv]
        nlinarith
      linarith
  have hsum : (2 + (ceilSeventhPower t : ℝ) / 2) * ν - ((ceilSeventhPower t : ℝ) + 2) * (6 * t⁻¹) ≤
      ∑ v, (μ - dist (a v) (γ (negatedNodeIndex _ v))) := by
    refine le_trans (le_of_eq ?_) (Finset.sum_le_sum fun v _ => hMarginLower v)
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    ring
  have two := hTailDistBound a (ν / 2) σ hKAddTwoLeP fun v hvGeTwo => by
    simp only [ha, nodeWeight, show ¬ (v : ℕ) < 2 by omega, ite_false]
    rw [normOf_smul, (hSection _).1]
    norm_num
    linarith
  have hV : a 0 ⊞₂ a 1 = q 0 ⊞₂ q (-1) := by simp [ha, nodeWeight, negatedNodeIndex]
  rw [hV] at two
  set V := q 0 ⊞₂ q (-1) with hVDef
  obtain ⟨hPairingLeft, hDistVSq⟩ := hPairing S σ hR.par hF hj hE
  have hNormBound : norm2 V ≤ 2 * ν := norm_box_le_two_mul_of_norm_eq _ _ (by linarith) (hSection 0).1 (hSection (-1)).1
  obtain ⟨h, hh⟩ : ∃ h, h = fiberInterpInt p (negatedNodeIndex (ceilSeventhPower t + 2)) a σ := ⟨_, rfl⟩
  rw [← hh] at two
  rw [← hh]
  have hNormUpper2 : norm2 h ≤ (2 + (ceilSeventhPower t : ℝ) / 2) * ν := by
    have := norm_le_norm_add_dist h V
    linarith
  have hIq : pairing2 h (γ σ) - pairing2 h (q σ) ≤ norm2 h * (3 * t⁻¹) :=
    (inner_sub_le_norm_mul_dist h (γ σ) (q σ)).trans (mul_le_mul_of_nonneg_left (hThreeDiv ▸ (hγ σ).2.1) (normOf_nonneg h))
  have hGammaAtA := (hγ σ).2.2 a hCoordZero
  rw [← hh] at hGammaAtA
  have hip := weighted_pairing_lower_bound hu0 hu1 hK hM3 hM hNuLower hNuLeL hD0 hD hμ hsum hGammaAtA hIq hNormUpper2
  obtain ⟨W, hW⟩ : ∃ W : ℝ≥0, W = (ceilSeventhPower t : ℝ≥0) / 2 := ⟨_, rfl⟩
  have hWr : (W : ℝ) = (ceilSeventhPower t : ℝ) / 2 := by rw [hW]; push_cast; ring
  have hLayoutSizeEq : totalNodeWeight t = W + 2 := by rw [hW, totalNodeWeight, add_comm]
  have hA := dist_sq_smul_box_le h (q σ) V W
  rw [(hSection σ).1, hPairingLeft, hWr] at hA
  have hA' : dist h (W • q σ ⊞₂ V) ^ 2 ≤ 2 * ((ceilSeventhPower t : ℝ) / 2) * (2 * lo η l ^ 2 * t⁻¹ ^ 4) := by
    have e1 := mul_le_mul_of_nonneg_left hip (show 0 ≤ (ceilSeventhPower t : ℝ) / 2 by positivity)
    have e2 : dist h V ^ 2 ≤ ((ceilSeventhPower t : ℝ) / 2 * ν) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg (by linarith) 2
    have hScaledBound9 := mul_le_mul_of_nonneg_left hDUpper (show 0 ≤ (ceilSeventhPower t : ℝ) / 2 by positivity)
    linarith
  have hB : dist V ((2 : ℝ≥0) • q σ) ^ 2 ≤ 2 * lo η l ^ 2 * t⁻¹ ^ 2 := by
    rw [hDistVSq]
    linarith [mul_le_mul_of_nonneg_left hw1 (sq_nonneg (lo η l))]
  have hLayoutSizePos : (0 : ℝ) < totalNodeWeight t := by rw [hLayoutSizeEq]; push_cast; positivity
  have hLayoutSizeCastEq : ((totalNodeWeight t : ℝ≥0) : ℝ) = 2 + (ceilSeventhPower t : ℝ) / 2 := by rw [hLayoutSizeEq]; push_cast; rw [hWr]; ring
  have hdist : dist h (totalNodeWeight t • q σ) ≤ dist h (W • q σ ⊞₂ V) + dist V ((2 : ℝ≥0) • q σ) := by
    rw [hLayoutSizeEq, ← smul_box_smul_same]
    refine (dist_triangle _ (W • q σ ⊞₂ V) _).trans (add_le_add le_rfl ?_)
    simpa using dist_box_le_add_dist (W • q σ) V (W • q σ) ((2 : ℝ≥0) • q σ)
  calc dist ((totalNodeWeight t)⁻¹ • h) (q σ) = ((totalNodeWeight t)⁻¹ : ℝ≥0) * dist h (totalNodeWeight t • q σ) := by
        conv_lhs => rw [← inv_smul_smul₀ (NNReal.coe_pos.1 hLayoutSizePos).ne' (q σ)]
        rw [MetricCone.dist_smul_smul]
    _ ≤ ((totalNodeWeight t)⁻¹ : ℝ≥0) * (dist h (W • q σ ⊞₂ V) + dist V ((2 : ℝ≥0) • q σ)) :=
        mul_le_mul_of_nonneg_left hdist (by positivity)
    _ ≤ 3 * lo η l * (inductionError t + t⁻¹ ^ 8) := by
        rw [NNReal.coe_inv, hLayoutSizeCastEq, inductionError]
        exact normalized_error_sum_bound htPos rfl hKu (by positivity) hLNonneg5 hA' hB

end ArithmeticCore.E.PrimeLifting
