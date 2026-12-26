/- Reading edition
Collects elementary inequalities among the parameters T, e and τ. These include bounds on
binary entropy plus a linear term and a polynomial bound on a logarithmic size expression.
-/

module

public import P.Zeta.P.PrimePowerApproximationConditions
public import P.ZeroEstimates.E.EntropyBoundsForPartitionPerturbations
public import P.ZeroEstimates.L.LocalSupportAndPartitionWeights

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ZetaTheory.PrimePowerApproximation.ScaleConstantBounds

open ZeroEstimates AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

variable {sc : InfiniteDepthScaling}

theorem thousand_T_e_le_level_one (hT : isAdmissible2 sc) : 1000 * sc.T * sc.e ≤ lowDigitSum sc 1 := by
  obtain ⟨hTLowerBound, -, he⟩ := hT
  have hThousandLeT : (1000 : ℝ) ≤ sc.T :=
    le_trans (by norm_num : (1000 : ℝ) ≤ 10 ^ 4) (le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hTLowerBound)
  clear hTLowerBound
  have hTPos : 0 < sc.T := by linarith
  have hsplit : sc.T * sc.T ^ (-20 : ℝ) = sc.T ^ (-(1 / 3 : ℝ)) * sc.T ^ (-(56 / 3 : ℝ)) := by
    calc sc.T * sc.T ^ (-20 : ℝ) = sc.T ^ (1 : ℝ) * sc.T ^ (-20 : ℝ) := by rw [Real.rpow_one]
      _ = sc.T ^ ((1 : ℝ) + -20) := (Real.rpow_add hTPos _ _).symm
      _ = sc.T ^ (-(1 / 3 : ℝ) + -(56 / 3)) := by norm_num
      _ = _ := Real.rpow_add hTPos _ _
  have hTNegPowLeInv : sc.T ^ (-(56 / 3 : ℝ)) ≤ sc.T ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
  have hinv : sc.T ^ (-1 : ℝ) ≤ 1 / 1000 := by
    rw [Real.rpow_neg_one, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hThousandLeT
  have hpos : 0 ≤ sc.T ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hTPos.le _
  unfold lowDigitSum
  rw [pow_one]
  calc 1000 * sc.T * sc.e ≤ 1000 * (sc.T * sc.T ^ (-20 : ℝ)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he hTPos.le) (by norm_num)
    _ = 1000 * (sc.T ^ (-(1 / 3 : ℝ)) * sc.T ^ (-(56 / 3 : ℝ))) := by rw [hsplit]
    _ ≤ 1000 * (sc.T ^ (-(1 / 3 : ℝ)) * (1 / 1000)) := by gcongr; linarith
    _ = sc.T ^ (-(1 / 3 : ℝ)) := by ring

theorem tau_mul_T_cube_le_e_four : sc.τ * sc.T ^ 3 ≤ sc.e ^ 4 := by
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTauLower := sc.tauPos
  have h1 : sc.τ ≤ sc.e ^ 4 / sc.T ^ 4 := by rw [← div_pow]; exact sc.tauBound2
  have hTCube : sc.T ^ 3 ≤ sc.T ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
  calc sc.τ * sc.T ^ 3 ≤ sc.e ^ 4 / sc.T ^ 4 * sc.T ^ 4 := by gcongr
    _ = sc.e ^ 4 := by field_simp

theorem binEntropy_add_le_sq {π L : ℝ} (h0 : 0 ≤ π) (hπ : π ≤ sc.e ^ 4) (hL : π * L ≤ sc.e ^ 4) :
    Real.binEntropy π + π * L ≤ (2 * sc.e) ^ 2 := by
  have he := sc.tPowInvPos
  have he1 := sc.e_le_one_hundredth
  have hESqLeOne : sc.e ^ 2 ≤ 1 := by nlinarith
  have hEFourthLeOne : sc.e ^ 4 ≤ 1 := pow_le_one₀ he.le (by linarith)
  have hb := binEntropy_le_three_mul_rpow h0 (by linarith)
  have hr : π ^ ((3 : ℝ) / 4) ≤ sc.e ^ 3 := by
    calc π ^ ((3 : ℝ) / 4) ≤ (sc.e ^ 4) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow h0 hπ (by norm_num)
      _ = sc.e ^ 3 := by rw [← Real.rpow_natCast sc.e 4, ← Real.rpow_mul he.le]; norm_num
  have hECubeLeSqDivHundred : sc.e ^ 3 ≤ sc.e ^ 2 / 100 := by
    have := mul_le_mul_of_nonneg_left he1 (sq_nonneg sc.e)
    nlinarith
  have hEFourthLeSq : sc.e ^ 4 ≤ sc.e ^ 2 := by
    have := mul_le_mul_of_nonneg_left hESqLeOne (sq_nonneg sc.e)
    nlinarith
  nlinarith

theorem conditionalEntropy_bound_le_two_e : entropyScale (sc.τ / 5) sc.T ≤ 2 * sc.e := by
  have he := sc.tPowInvPos
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_T
  have hTauLower := sc.tauPos
  have hc := tau_mul_T_cube_le_e_four (sc := sc)
  have hTCube : sc.T ≤ sc.T ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have h1 : sc.τ * sc.T ≤ sc.e ^ 4 := le_trans (mul_le_mul_of_nonneg_left hTCube hTauLower.le) hc
  have h2 : sc.τ ≤ sc.e ^ 4 := by nlinarith
  unfold entropyScale
  rw [show 2 * sc.e = √((2 * sc.e) ^ 2) from (Real.sqrt_sq (by linarith)).symm]
  exact Real.sqrt_le_sqrt (binEntropy_add_le_sq (by positivity) (by linarith) (by nlinarith))

theorem ten_pow_thousandth_le_T (hT : isAdmissible2 sc) : 10 * sc.T ^ (1 / 1000 : ℝ) ≤ sc.T := by
  have hTenPowLeT : (10 : ℝ) ^ 1000 ≤ sc.T := le_trans (pow_le_pow_right₀ (by norm_num) (by norm_num)) hT.1
  have hTPos : 0 < sc.T := lt_of_lt_of_le (by positivity) hTenPowLeT
  obtain ⟨u, hu⟩ : ∃ u, u = sc.T ^ (1 / 1000 : ℝ) := ⟨_, rfl⟩
  rw [← hu]
  have hu0 : 0 ≤ u := hu ▸ Real.rpow_nonneg hTPos.le _
  have hTEqUPow : sc.T = u ^ 1000 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hTPos.le]; norm_num
  have hTenLeU : 10 ≤ u := by
    by_contra h
    push_neg at h
    have hlt : u ^ 1000 < 10 ^ 1000 := pow_lt_pow_left₀ h hu0 (by norm_num)
    rw [hTEqUPow] at hTenPowLeT
    exact (not_le.2 hlt) hTenPowLeT
  have hu2 : u ^ 2 ≤ u ^ 1000 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hm := mul_le_mul_of_nonneg_right hTenLeU hu0
  rw [hTEqUPow]
  nlinarith

theorem log_size_bound_sq_le {G e N Λ : ℝ} (hG : 100 ≤ G) (he : 0 < e) (he1 : e ≤ 1 / 100) (hN : 1 ≤ N)
    (hNLeG5 : 10 * N ≤ G) (hΛ : (G / e) ^ 20 ≤ Λ) :
    (N * G + 2000 * N * (N * (G + 2)) * Real.log (2 * (N * (G + 2)) / e)) ^ 2 ≤ Λ := by
  obtain ⟨S', hS'⟩ : ∃ S', S' = N * (G + 2) := ⟨_, rfl⟩
  rw [← hS']
  have hOneLeG : 1 ≤ G := by linarith
  have hNLeG : N ≤ G := by linarith
  have hNNonneg : 0 ≤ N := by linarith
  have hSPrimePos : 0 < S' := by rw [hS']; positivity
  have hSLe : S' ≤ 2 * G ^ 2 := by
    have h1 : N * (G + 2) ≤ G * (G + 2) := mul_le_mul_of_nonneg_right hNLeG (by linarith)
    nlinarith
  have hq : 1 ≤ 2 * S' / e := by rw [le_div_iff₀ he]; nlinarith
  have hLogRatioNonneg : 0 ≤ Real.log (2 * S' / e) := Real.log_nonneg hq
  have hLogRatioLeRatio : Real.log (2 * S' / e) ≤ 2 * S' / e :=
    (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  obtain ⟨I, hI⟩ : ∃ I, I = N * G + 2000 * N * S' * Real.log (2 * S' / e) := ⟨_, rfl⟩
  rw [← hI]
  have hI0 : 0 ≤ I := by rw [hI]; positivity
  have hinner : e * I ≤ 16001 * G ^ 5 := by
    have h1 : e * (N * G) ≤ G ^ 5 := by
      have : e * (N * G) ≤ 1 * (G * G) :=
        mul_le_mul (by linarith) (mul_le_mul_of_nonneg_right hNLeG (by linarith)) (by positivity) (by norm_num)
      have hGGLeG5 : G * G ≤ G ^ 5 := by
        have : G ^ 2 ≤ G ^ 5 := pow_le_pow_right₀ hOneLeG (by norm_num)
        nlinarith
      linarith
    have h2 : e * (2000 * N * S' * Real.log (2 * S' / e)) ≤ 4000 * N * S' ^ 2 := by
      have : e * (2000 * N * S' * Real.log (2 * S' / e)) ≤ e * (2000 * N * S' * (2 * S' / e)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hLogRatioLeRatio (by positivity)) he.le
      calc _ ≤ e * (2000 * N * S' * (2 * S' / e)) := this
        _ = 4000 * N * S' ^ 2 := by field_simp; ring
    have h3 : 4000 * N * S' ^ 2 ≤ 16000 * G ^ 5 := by
      have hS2 : S' ^ 2 ≤ 4 * G ^ 4 := by nlinarith
      have : N * S' ^ 2 ≤ G * (4 * G ^ 4) := mul_le_mul hNLeG hS2 (by positivity) (by linarith)
      nlinarith
    calc e * I = e * (N * G) + e * (2000 * N * S' * Real.log (2 * S' / e)) := by rw [hI]; ring
      _ ≤ 16001 * G ^ 5 := by linarith
  have hsq : (e * I) ^ 2 ≤ (16001 * G ^ 5) ^ 2 := pow_le_pow_left₀ (by positivity) hinner 2
  have hConstSqLeGTenth : (16001 : ℝ) ^ 2 ≤ G ^ 10 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hG 10)
  have hScaledGFifthSqLeGTwenty : (16001 * G ^ 5) ^ 2 ≤ G ^ 20 := by
    have e1 : (16001 * G ^ 5) ^ 2 = 16001 ^ 2 * G ^ 10 := by ring
    have e2 : G ^ 20 = G ^ 10 * G ^ 10 := by ring
    rw [e1, e2]; exact mul_le_mul_of_nonneg_right hConstSqLeGTenth (by positivity)
  have hGTwentyLeLambdaESq : G ^ 20 ≤ Λ * e ^ 2 := by
    have hOneLeInvE : 1 ≤ 1 / e := by rw [le_div_iff₀ he]; linarith
    have h1 : (G / e) ^ 20 * e ^ 2 = G ^ 20 * (1 / e) ^ 18 := by field_simp <;> ring
    have h2 : G ^ 20 ≤ G ^ 20 * (1 / e) ^ 18 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hOneLeInvE)
    have h3 : (G / e) ^ 20 * e ^ 2 ≤ Λ * e ^ 2 := mul_le_mul_of_nonneg_right hΛ (by positivity)
    linarith
  have hfin : I ^ 2 * e ^ 2 ≤ Λ * e ^ 2 := by
    have : (e * I) ^ 2 = I ^ 2 * e ^ 2 := by ring
    linarith
  exact le_of_mul_le_mul_right hfin (by positivity)

end ZetaTheory.PrimePowerApproximation.ScaleConstantBounds
