/- Reading edition
Combines many real parameter inequalities into an error budget, shows polylogarithmic
terms stay below Nβ/2 under power constraints, and assembles these into a bound on a
log-weighted sum over primes.
-/

module
public import Mathlib
public import P.AuxiliaryBounds.L.LogWeightedPairingsAndEntropyScale
public import P.AuxiliaryBounds.I.InfiniteDepthScalingInequalities

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

namespace ZeroEstimates.EntropyNormBounds

theorem weighted_error_budget_le {N cardSigma T T' β ε z Λ M baseBound9 gapBound LinearGroup secondTerm3 thirdTerm2 firstMain secondMain firstErr secondErr2 B₁ W b₁ b₂ tailSum slotDegree err E E' δ : ℝ}
    (hN : 1 ≤ N) (hn : 1 ≤ cardSigma) (hT : 100 ≤ T) (hT' : 256 * T ^ 2 ≤ T')
    (hε : 0 ≤ ε) (hz : 0 ≤ z) (hzLeT : z ≤ T) (hΛ : 0 ≤ Λ) (hM : 0 ≤ M) (hβ : 0 ≤ β)
    (h0 : 0 ≤ firstMain + secondMain + 2 * B₁ - 2 * b₂ + b₁ + W + (2 * E + E' + 60 * δ) * slotDegree)
    (hFirstBound15 : firstMain ≤ N * baseBound9 - N * LinearGroup + N * cardSigma * (Λ * (β / T') + 100 * ε * √z * M) + firstErr)
    (hSecondBound16 : secondMain ≤ N * gapBound - N * secondTerm3 + N * cardSigma * (Λ * (β / T') + 100 * ε * √z * M) + secondErr2)
    (hp : b₁ - 2 * b₂ ≤ N * thirdTerm2 + cardSigma * N * M * err + 2 * tailSum * Λ)
    (hY : tailSum ≤ 10 * T ^ 4 * (cardSigma * N)) (hSlotLe4 : slotDegree ≤ M * √(cardSigma * N * z))
    (hE : E = 2 * (ε + 1 / T') * √(cardSigma * N)) (hRenamed : E' = (T ^ 3)⁻¹ * √(cardSigma * N)) (hδ : δ = T'⁻¹)
    (hErrLe13 : err ≤ 1 / (4 * T)) (hTPowSum : 20 * T ^ 4 * Λ ≤ β / 2) (hX : firstErr + secondErr2 + 2 * B₁ + W ≤ N * β / 2) :
    LinearGroup + secondTerm3 - thirdTerm2 ≤ baseBound9 + gapBound + cardSigma * (Λ * (β / T) + 300 * ε * √z * M + M / T) + cardSigma * β := by
  have hTPos24 : 0 < T := by linarith
  have hTPrimePos : 0 < T' := by have : 0 < 256 * T ^ 2 := by positivity
                                 linarith
  have ha : 1 ≤ cardSigma * N := one_le_mul_of_one_le_of_one_le hn hN
  have ha0 : 0 ≤ cardSigma * N := by linarith
  set s := √(cardSigma * N) with hs
  have hss : s * s = cardSigma * N := Real.mul_self_sqrt ha0
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsa : s ≤ cardSigma * N := by nlinarith only [hss, hs0, ha]
  have hSqrtProductEq : √(cardSigma * N * z) = s * √z := Real.sqrt_mul ha0 z
  have hZNonneg3 : 0 ≤ √z := Real.sqrt_nonneg z
  have hSqrtZLeT : √z ≤ T := Real.sqrt_le_iff.mpr ⟨hTPos24.le, by nlinarith only [hzLeT, hT, hz]⟩
  have hErrorSumNonneg : 0 ≤ 2 * E + E' + 60 * δ := by rw [hE, hRenamed, hδ]; positivity
  have h1 : (2 * E + E' + 60 * δ) * slotDegree ≤ (2 * E + E' + 60 * δ) * (M * √(cardSigma * N * z)) :=
    mul_le_mul_of_nonneg_left hSlotLe4 hErrorSumNonneg
  have hScaledSDivLe : 60 * (s / T') ≤ 60 * ((cardSigma * N) / T') := by
    have := div_le_div_of_nonneg_right hsa hTPrimePos.le
    linarith
  have hMSqrtZNonneg : 0 ≤ M * √z := mul_nonneg hM hZNonneg3
  have h2 : (2 * E + E' + 60 * δ) * (M * √(cardSigma * N * z)) ≤
      cardSigma * N * (M * √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) := by
    rw [hE, hRenamed, hδ, hSqrtProductEq]
    have e1 : (2 * (2 * (ε + 1 / T') * s) + (T ^ 3)⁻¹ * s + 60 * T'⁻¹) * (M * (s * √z)) =
        M * √z * ((4 * ε + 4 / T' + (T ^ 3)⁻¹) * (s * s) + 60 * (s / T')) := by ring
    rw [e1, hss]
    calc M * √z * ((4 * ε + 4 / T' + (T ^ 3)⁻¹) * (cardSigma * N) + 60 * (s / T'))
        ≤ M * √z * ((4 * ε + 4 / T' + (T ^ 3)⁻¹) * (cardSigma * N) + 60 * ((cardSigma * N) / T')) :=
          mul_le_mul_of_nonneg_left (by linarith) hMSqrtZNonneg
      _ = cardSigma * N * (M * √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) := by ring
  have hTwoLambdaTermLe : 2 * tailSum * Λ ≤ cardSigma * N * (β / 2) := by
    have h3 : 2 * tailSum * Λ ≤ 2 * (10 * T ^ 4 * (cardSigma * N)) * Λ :=
      mul_le_mul_of_nonneg_right (by linarith) hΛ
    have h4 : 2 * (10 * T ^ 4 * (cardSigma * N)) * Λ = cardSigma * N * (20 * T ^ 4 * Λ) := by ring
    have h5 : cardSigma * N * (20 * T ^ 4 * Λ) ≤ cardSigma * N * (β / 2) := mul_le_mul_of_nonneg_left hTPowSum ha0
    linarith
  have hBetaLe21 : N * β / 2 ≤ cardSigma * N * (β / 2) := by
    have : N * β / 2 = 1 * N * (β / 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn (by linarith)) (by linarith)
  have hsum : N * (LinearGroup + secondTerm3 - thirdTerm2) ≤ N * (baseBound9 + gapBound) + N * cardSigma * (2 * (Λ * (β / T')) +
      M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) + cardSigma * N * β := by
    have hSigmaNMErrEq : cardSigma * N * M * err = N * cardSigma * (M * err) := by ring
    have hM2 : cardSigma * N * (M * √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) =
        N * cardSigma * (M * (√z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) := by ring
    have hScaledErrorEq : N * cardSigma * (2 * (Λ * (β / T')) + M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) =
        2 * (N * cardSigma * (Λ * (β / T') + 100 * ε * √z * M)) + N * cardSigma * (M * err) +
          N * cardSigma * (M * (√z * (4 * ε + 64 / T' + (T ^ 3)⁻¹))) := by ring
    have hnb : cardSigma * N * β = cardSigma * N * (β / 2) + cardSigma * N * (β / 2) := by ring
    rw [hScaledErrorEq, hnb]
    linarith [h0, hFirstBound15, hSecondBound16, hp, h1, h2, hTwoLambdaTermLe, hX, hBetaLe21, hSigmaNMErrEq, hM2]
  have hCombinedErrorLe : 2 * (Λ * (β / T')) + M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) ≤
      Λ * (β / T) + 300 * ε * √z * M + M / T := by
    have hTLeSq : T ≤ T ^ 2 := by nlinarith only [hT]
    have hb1 : β / T' ≤ β / (2 * T) := div_le_div_of_nonneg_left hβ (by positivity) (by linarith)
    have hb2 : 2 * (Λ * (β / T')) ≤ Λ * (β / T) := by
      have : β / (2 * T) = β / T / 2 := by field_simp
      have h' := mul_le_mul_of_nonneg_left hb1 hΛ
      rw [this] at h'
      linarith
    have hSqrtZDivTPrimeLe : √z * (64 / T') ≤ 1 / (4 * T) := by
      have : 64 / T' ≤ 64 / (256 * T ^ 2) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hT'
      have hDivTSqEq : 64 / (256 * T ^ 2) = 1 / (4 * T) / T := by field_simp; ring
      calc √z * (64 / T') ≤ T * (64 / (256 * T ^ 2)) := mul_le_mul hSqrtZLeT this (by positivity) hTPos24.le
        _ = 1 / (4 * T) := by rw [hDivTSqEq]; field_simp
    have hSqrtZInvCubeLe : √z * (T ^ 3)⁻¹ ≤ 1 / (4 * T) := by
      have h3 : √z * (T ^ 3)⁻¹ ≤ T * (T ^ 3)⁻¹ := mul_le_mul_of_nonneg_right hSqrtZLeT (by positivity)
      have h4 : T * (T ^ 3)⁻¹ = 1 / T / T := by field_simp
      have h5 : 1 / T / T ≤ 1 / (4 * T) := by
        rw [div_div, one_div_le_one_div (by positivity) (by positivity)]; nlinarith only [hT]
      linarith
    have hq : err + √z * (64 / T' + (T ^ 3)⁻¹) ≤ 1 / T := by
      have : 1 / T = 1 / (4 * T) + 1 / (4 * T) + 1 / (4 * T) + 1 / (4 * T) := by field_simp; ring
      have : 0 < 1 / (4 * T) := by positivity
      linarith
    have hMq : M * (err + √z * (64 / T' + (T ^ 3)⁻¹)) ≤ M * (1 / T) := mul_le_mul_of_nonneg_left hq hM
    have hEpsSqrtZMNonneg : 0 ≤ ε * √z * M := by positivity
    have e2 : M * (200 * ε * √z + err + √z * (4 * ε + 64 / T' + (T ^ 3)⁻¹)) =
        204 * (ε * √z * M) + M * (err + √z * (64 / T' + (T ^ 3)⁻¹)) := by ring
    have hMDivTEq : M / T = M * (1 / T) := by ring
    rw [e2, hMDivTEq]
    linarith
  have hNPos : 0 < N := by linarith
  have hfin : N * (LinearGroup + secondTerm3 - thirdTerm2) ≤ N * (baseBound9 + gapBound + cardSigma * (Λ * (β / T) + 300 * ε * √z * M + M / T) + cardSigma * β) := by
    have := mul_le_mul_of_nonneg_left hCombinedErrorLe (by positivity : (0 : ℝ) ≤ N * cardSigma)
    linarith
  exact le_of_mul_le_mul_left hfin hNPos

theorem polylog_terms_le_half_N_beta {T T' N R β G G₁ cardSigma z r : ℝ} {degree17 c : ℕ} (hT : 100 ≤ T) (hT' : T' = T ^ 20)
    (hN1 : 1 ≤ N) (hN2 : N ≤ T' ^ degree17 + 1) (hR : 1 ≤ R) (hRPowLe2 : R ^ c ≤ β) (hTPowLe17 : T ^ c ≤ β)
    (hc : 200 * (degree17 + 3) * (degree17 + 3) ≤ c) (hLogNonneg60 : 0 ≤ Real.log (β * G)) (hG : Real.log (β * G) ≤ 2 * T')
    (hLogNonneg55 : 0 ≤ Real.log (β * G₁)) (hG₁ : Real.log (β * G₁) ≤ 2 * T') (hSigmaNonneg13 : 0 ≤ cardSigma) (hn : cardSigma ≤ T)
    (hZNonneg3 : 0 ≤ z) (hzLeT : z ≤ T) (hr0 : 0 ≤ r) (hr : r ≤ 2 * T ^ 3) :
    (N * R * T' * Real.log (β * G₁)) ^ degree17 + (N * R * T' * Real.log (β * G)) ^ degree17 +
        2 * (r * (2000 * (√(cardSigma * N * z) + 2))) +
        10 ^ 6 * (N * R * T') ^ (degree17 + 2) * Real.log (100 * (N * R * T') ^ (degree17 + 2) / T'⁻¹) ≤ N * β / 2 := by
  have hOneLeT24 : (1 : ℝ) ≤ T := by linarith
  have hTPos24 : (0 : ℝ) < T := by linarith
  have hTFifthLeTPrime : T ^ 5 ≤ T' := by rw [hT']; exact pow_le_pow_right₀ hOneLeT24 (by norm_num)
  have hTLeTPrime : T ≤ T' := by rw [hT']; exact le_self_pow₀ hOneLeT24 (by norm_num)
  have hOneLeTPrime : (1 : ℝ) ≤ T' := by linarith
  set Q := N * R * T' with hQ
  have hOneLeNR : 1 ≤ N * R := one_le_mul_of_one_le_of_one_le hN1 hR
  have hTPrimeLeQ : T' ≤ Q := by rw [hQ]; nlinarith only [hOneLeNR, hOneLeTPrime]
  have hNLeQ : N ≤ Q := by
    rw [hQ]
    have : N ≤ N * R := le_mul_of_one_le_right (by linarith) hR
    nlinarith only [this, hOneLeTPrime, hOneLeNR]
  have hOneLeQ : 1 ≤ Q := by linarith
  have hQNonneg : 0 ≤ Q := by linarith
  set m := 3 * degree17 + 5 with hm
  have hQPowMono : ∀ k : ℕ, k ≤ m → Q ^ k ≤ Q ^ m := fun k hk => pow_le_pow_right₀ hOneLeQ hk
  have hX : ∀ G' : ℝ, 0 ≤ Real.log (β * G') → Real.log (β * G') ≤ 2 * T' →
      (N * R * T' * Real.log (β * G')) ^ degree17 ≤ Q ^ m := by
    intro G' h0 h1
    have hb : N * R * T' * Real.log (β * G') ≤ Q ^ 3 := by
      have h2 : 2 * T' ≤ Q ^ 2 := by
        calc 2 * T' ≤ T' * T' := by nlinarith only [hTLeTPrime, hT]
          _ ≤ Q ^ 2 := by rw [sq]; exact mul_le_mul hTPrimeLeQ hTPrimeLeQ (by linarith) hQNonneg
      calc N * R * T' * Real.log (β * G') ≤ Q * (2 * T') := mul_le_mul_of_nonneg_left h1 hQNonneg
        _ ≤ Q * Q ^ 2 := mul_le_mul_of_nonneg_left h2 hQNonneg
        _ = Q ^ 3 := by ring
    calc (N * R * T' * Real.log (β * G')) ^ degree17 ≤ (Q ^ 3) ^ degree17 := pow_le_pow_left₀ (by positivity) hb degree17
      _ = Q ^ (3 * degree17) := by rw [← pow_mul]
      _ ≤ Q ^ m := hQPowMono _ (by omega)
  have hXFirst := hX G₁ hLogNonneg55 hG₁
  have hXB := hX G hLogNonneg60 hG
  have hB : 2 * (r * (2000 * (√(cardSigma * N * z) + 2))) ≤ 32000 * Q ^ m := by
    have hx0 : 0 ≤ cardSigma * N * z := by positivity
    have hsq : √(cardSigma * N * z) ≤ cardSigma * N * z + 1 := by
      rw [Real.sqrt_le_left] <;> nlinarith [hx0]
    have hnz : cardSigma * z ≤ T ^ 2 := by nlinarith
    have h1 : cardSigma * N * z ≤ T ^ 2 * N := by nlinarith
    have h2 : √(cardSigma * N * z) + 2 ≤ 4 * T ^ 2 * N := by nlinarith
    have h3 : 2 * (r * (2000 * (√(cardSigma * N * z) + 2))) ≤ 2 * (2 * T ^ 3 * (2000 * (4 * T ^ 2 * N))) := by
      have : 0 ≤ √(cardSigma * N * z) + 2 := by positivity
      gcongr
    have h4 : 2 * (2 * T ^ 3 * (2000 * (4 * T ^ 2 * N))) = 32000 * (T ^ 5 * N) := by ring
    have h5 : T ^ 5 * N ≤ Q * Q := mul_le_mul (hTFifthLeTPrime.trans hTPrimeLeQ) hNLeQ (by linarith) hQNonneg
    have h6 : Q * Q ≤ Q ^ m := by rw [← sq]; exact hQPowMono 2 (by omega)
    linarith
  have hW : 10 ^ 6 * Q ^ (degree17 + 2) * Real.log (100 * Q ^ (degree17 + 2) / T'⁻¹) ≤ 10 ^ 8 * Q ^ m := by
    have hl : Real.log (100 * Q ^ (degree17 + 2) / T'⁻¹) ≤ 100 * Q ^ (degree17 + 3) := by
      rw [div_inv_eq_mul]
      have hpos : 0 ≤ 100 * Q ^ (degree17 + 2) * T' := by positivity
      calc Real.log (100 * Q ^ (degree17 + 2) * T') ≤ 100 * Q ^ (degree17 + 2) * T' := Real.log_le_self hpos
        _ ≤ 100 * Q ^ (degree17 + 2) * Q := mul_le_mul_of_nonneg_left hTPrimeLeQ (by positivity)
        _ = 100 * Q ^ (degree17 + 3) := by ring
    calc 10 ^ 6 * Q ^ (degree17 + 2) * Real.log (100 * Q ^ (degree17 + 2) / T'⁻¹)
        ≤ 10 ^ 6 * Q ^ (degree17 + 2) * (100 * Q ^ (degree17 + 3)) := mul_le_mul_of_nonneg_left hl (by positivity)
      _ = 10 ^ 8 * Q ^ (2 * degree17 + 5) := by ring
      _ ≤ 10 ^ 8 * Q ^ m := mul_le_mul_of_nonneg_left (hQPowMono _ (by omega)) (by norm_num)
  have hQb : Q ≤ 2 * R * T ^ (20 * degree17 + 20) := by
    have h1 : Q ≤ (T' ^ degree17 + 1) * R * T' := by
      rw [hQ]; gcongr
    have h2 : (T' ^ degree17 + 1) * R * T' ≤ 2 * R * T' ^ (degree17 + 1) := by
      have : 1 ≤ T' ^ degree17 := one_le_pow₀ hOneLeTPrime
      have e : 2 * R * T' ^ (degree17 + 1) = (T' ^ degree17 + T' ^ degree17) * R * T' := by ring
      rw [e]; gcongr
    have e2 : T' ^ (degree17 + 1) = T ^ (20 * degree17 + 20) := by rw [hT', ← pow_mul]; ring_nf
    linarith [e2 ▸ h2]
  set a := 5 + m + (20 * degree17 + 20) * m with ha
  have hScaledQPowLe : 2 * 10 ^ 9 * Q ^ m ≤ T ^ a * R ^ m := by
    have h1 : Q ^ m ≤ (2 * R * T ^ (20 * degree17 + 20)) ^ m := pow_le_pow_left₀ hQNonneg hQb m
    have h2 : (2 * R * T ^ (20 * degree17 + 20)) ^ m = 2 ^ m * R ^ m * T ^ ((20 * degree17 + 20) * m) := by
      rw [mul_pow, mul_pow, ← pow_mul]
    have h3 : (2 : ℝ) ^ m ≤ T ^ m := pow_le_pow_left₀ (by norm_num) (by linarith) m
    have h4 : (2 * 10 ^ 9 : ℝ) ≤ T ^ 5 := by
      calc (2 * 10 ^ 9 : ℝ) ≤ 100 ^ 5 := by norm_num
        _ ≤ T ^ 5 := pow_le_pow_left₀ (by norm_num) hT 5
    have e : T ^ a = T ^ 5 * T ^ m * T ^ ((20 * degree17 + 20) * m) := by rw [ha, pow_add, pow_add]
    rw [e]
    calc 2 * 10 ^ 9 * Q ^ m ≤ 2 * 10 ^ 9 * (2 ^ m * R ^ m * T ^ ((20 * degree17 + 20) * m)) := by
          rw [← h2]; gcongr
      _ ≤ T ^ 5 * (T ^ m * R ^ m * T ^ ((20 * degree17 + 20) * m)) := by gcongr
      _ = T ^ 5 * T ^ m * T ^ ((20 * degree17 + 20) * m) * R ^ m := by ring
  have hab : 2 * a ≤ c ∧ 2 * m ≤ c := by
    constructor <;> nlinarith [hc]
  have hProductSqLeBetaSq : (T ^ a * R ^ m) ^ 2 ≤ β ^ 2 := by
    have h1 : (T ^ a * R ^ m) ^ 2 = T ^ (2 * a) * R ^ (2 * m) := by ring
    rw [h1, sq β]
    exact mul_le_mul ((pow_le_pow_right₀ hOneLeT24 hab.1).trans hTPowLe17) ((pow_le_pow_right₀ hR hab.2).trans hRPowLe2)
      (by positivity) (le_trans (by positivity) hTPowLe17)
  have hBetaNonneg : 0 ≤ β := le_trans (by positivity) hTPowLe17
  have hTPowRPowLeBeta : T ^ a * R ^ m ≤ β := (pow_le_pow_iff_left₀ (by positivity) hBetaNonneg two_ne_zero).mp hProductSqLeBetaSq
  have hQPowNonneg : 0 ≤ Q ^ m := by positivity
  have hBetaLe21 : β ≤ N * β := le_mul_of_one_le_left hBetaNonneg hN1
  linarith

theorem prime_log_weighted_sum_le {σ : Type} [Fintype σ] [Nonempty σ] {Ps : Finset Nat.Primes} {N degree17 c : ℕ}
    {firstWeight2 secondWeight2 s : σ → Nat.Primes → ℝ} {radius7 : Nat.Primes → ℝ}
    {T T' β ε z R baseBound9 gapBound r b₁ b₂ slotDegree tailSum : ℝ} {sc' scaleData3 : InfiniteDepthScaling}
    (hT : 100 ≤ T) (hT' : T' = T ^ 20) (hNGe : T' ^ degree17 ≤ N) (hN2 : (N : ℝ) ≤ T' ^ degree17 + 1) (hR : 1 ≤ R)
    (hRPowLe2 : R ^ c ≤ β) (hTPowLe17 : T ^ c ≤ β) (hc : 200 * (degree17 + 3) * (degree17 + 3) ≤ c)
    (hOneLeBeta10 : 1 ≤ β) (hLogBeta : Real.log β ≤ T) (hScalePrimeT : sc'.T = T') (hScaleT2 : scaleData3.T = T')
    (hCardLe55 : (Fintype.card σ : ℝ) ≤ T) (hZNonneg3 : 0 ≤ z) (hzLeT : z ≤ T) (hε : 0 ≤ ε) (hr1 : 1 ≤ r)
    (hr : r ≤ 2 * T ^ 3) (hPs : ∀ P ∈ Ps, (P : ℝ) ≤ T) (hSupWeightNonneg2 : ∀ P, 0 ≤ radius7 P)
    (h0 : 0 ≤ N * (baseBound9 - ∑ P ∈ Ps, Real.log P * ∑ α, (firstWeight2 α P - β / T' - 100 * ε * radius7 P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * scaleData3.G)) ^ degree17 +
      (N * (gapBound - ∑ P ∈ Ps, Real.log P * ∑ α, (secondWeight2 α P - β / T' - 100 * ε * radius7 P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * sc'.G)) ^ degree17) +
      2 * (r * (2000 * (Real.sqrt (Fintype.card σ * N * z) + 2))) - 2 * b₂ + b₁ +
      10 ^ 6 * (N * R * T') ^ (degree17 + 2) * Real.log (100 * (N * R * T') ^ (degree17 + 2) / T'⁻¹) +
      (2 * (2 * (ε + 1 / T') * Real.sqrt (Fintype.card σ * N)) +
        (T ^ 3)⁻¹ * Real.sqrt (Fintype.card σ * N) + 60 * T'⁻¹) * slotDegree)
    (hp : b₁ - 2 * b₂ ≤ ∑ P ∈ Ps, Real.log P *
      (∑ copyIndex2 : σ × Fin N, s copyIndex2.1 P * Real.log P + radius7 P * (Fintype.card (σ × Fin N) *
        (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
          ((T ^ 20)⁻¹ + 2 * entropyScale (2 * (T ^ 40)⁻¹) (2 * T)))) + 2 * tailSum))
    (hY : tailSum ≤ 10 * T ^ 4 * (Fintype.card σ * N))
    (hErrLe13 : 3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
      ((T ^ 20)⁻¹ + 2 * entropyScale (2 * (T ^ 40)⁻¹) (2 * T)) ≤ 1 / (4 * T))
    (hLogSum9 : ∑ P ∈ Ps, Real.log P ≤ 2 * T ^ 2)
    (hSlotLe4 : slotDegree ≤ ∑ P ∈ Ps, Real.log P * (radius7 P * Real.sqrt (Fintype.card (σ × Fin N) * z))) :
    ∑ P ∈ Ps, Real.log P * ∑ α, (firstWeight2 α P + secondWeight2 α P - s α P * Real.log P) ≤
      baseBound9 + gapBound + Fintype.card σ * ∑ P ∈ Ps, Real.log P *
        (β / T + 300 * ε * radius7 P * Real.sqrt z + radius7 P / T) + Fintype.card σ * β := by
  have hOneLeT24 : (1 : ℝ) ≤ T := by linarith
  have hOneLeTPrime : (1 : ℝ) ≤ T' := by rw [hT']; exact one_le_pow₀ hOneLeT24
  have hN : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ hOneLeTPrime) hNGe
  have hn : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast Fintype.card_pos
  have hScaledTSqLeTPrime : 256 * T ^ 2 ≤ T' := by
    rw [hT']
    have hTwoFiftySixLeTPow : (256 : ℝ) ≤ T ^ 18 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hT 18)
    have e : T ^ 20 = T ^ 18 * T ^ 2 := by ring
    rw [e]; exact mul_le_mul_of_nonneg_right hTwoFiftySixLeTPow (by positivity)
  have hβ : 0 ≤ β := le_trans (by positivity) hTPowLe17
  have hLogPrimeNonneg : ∀ P : Nat.Primes, 0 ≤ Real.log P := fun P =>
    Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  have hΛ : 0 ≤ ∑ P ∈ Ps, Real.log P := Finset.sum_nonneg fun P _ => hLogPrimeNonneg P
  have hM : 0 ≤ ∑ P ∈ Ps, Real.log P * radius7 P := Finset.sum_nonneg fun P _ => mul_nonneg (hLogPrimeNonneg P) (hSupWeightNonneg2 P)
  have hcard : (Fintype.card (σ × Fin N) : ℝ) = Fintype.card σ * N := by
    rw [Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hWeightedSumExpand : ∀ g' : σ → Nat.Primes → ℝ, ∑ P ∈ Ps, Real.log P * ∑ α, (g' α P - β / T' - 100 * ε * radius7 P * Real.sqrt z) =
      ∑ P ∈ Ps, Real.log P * ∑ α, g' α P - Fintype.card σ * ((∑ P ∈ Ps, Real.log P) * (β / T') +
        100 * ε * Real.sqrt z * ∑ P ∈ Ps, Real.log P * radius7 P) := by
    intro g'
    calc ∑ P ∈ Ps, Real.log P * ∑ α, (g' α P - β / T' - 100 * ε * radius7 P * Real.sqrt z)
        = ∑ P ∈ Ps, (Real.log P * ∑ α, g' α P - Fintype.card σ * (Real.log P * (β / T') +
            100 * ε * Real.sqrt z * (Real.log P * radius7 P))) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
      _ = _ := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
            ← Finset.mul_sum]
  have hFirstBound15 : (N : ℝ) * (baseBound9 - ∑ P ∈ Ps, Real.log P * ∑ α, (firstWeight2 α P - β / T' - 100 * ε * radius7 P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * scaleData3.G)) ^ degree17 ≤
      N * baseBound9 - N * ∑ P ∈ Ps, Real.log P * ∑ α, firstWeight2 α P + N * Fintype.card σ * ((∑ P ∈ Ps, Real.log P) * (β / T') +
        100 * ε * Real.sqrt z * ∑ P ∈ Ps, Real.log P * radius7 P) + (N * R * T' * Real.log (β * scaleData3.G)) ^ degree17 := by
    rw [hWeightedSumExpand firstWeight2]; ring_nf; exact le_rfl
  have hSecondBound16 : (N : ℝ) * (gapBound - ∑ P ∈ Ps, Real.log P * ∑ α, (secondWeight2 α P - β / T' - 100 * ε * radius7 P * Real.sqrt z)) +
        (N * R * T' * Real.log (β * sc'.G)) ^ degree17 ≤
      N * gapBound - N * ∑ P ∈ Ps, Real.log P * ∑ α, secondWeight2 α P + N * Fintype.card σ * ((∑ P ∈ Ps, Real.log P) * (β / T') +
        100 * ε * Real.sqrt z * ∑ P ∈ Ps, Real.log P * radius7 P) + (N * R * T' * Real.log (β * sc'.G)) ^ degree17 := by
    rw [hWeightedSumExpand secondWeight2]; ring_nf; exact le_rfl
  have hp' : b₁ - 2 * b₂ ≤ N * ∑ P ∈ Ps, Real.log P * ∑ α, s α P * Real.log P +
      Fintype.card σ * N * (∑ P ∈ Ps, Real.log P * radius7 P) *
        (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
          ((T ^ 20)⁻¹ + 2 * entropyScale (2 * (T ^ 40)⁻¹) (2 * T))) + 2 * tailSum * ∑ P ∈ Ps, Real.log P := by
    refine le_trans hp (le_of_eq ?_)
    have hProductIndexSumEq : ∀ P : Nat.Primes, ∑ copyIndex2 : σ × Fin N, s copyIndex2.1 P * Real.log P =
        N * ∑ α, s α P * Real.log P := by
      intro P
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc ∑ P ∈ Ps, Real.log P * (∑ copyIndex2 : σ × Fin N, s copyIndex2.1 P * Real.log P + radius7 P * (Fintype.card (σ × Fin N) *
          (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) + 10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) *
            ((T ^ 20)⁻¹ + 2 * entropyScale (2 * (T ^ 40)⁻¹) (2 * T)))) + 2 * tailSum)
        = ∑ P ∈ Ps, ((N : ℝ) * (Real.log P * ∑ α, s α P * Real.log P) +
            Fintype.card σ * N * (3 * (T ^ 20)⁻¹ + 4 * (2 * T) / (2 * ⌈T ^ 3⌉₊ : ℕ) +
              10 * (2 * ⌈T ^ 3⌉₊ : ℕ) * (2 * T) * ((T ^ 20)⁻¹ + 2 * entropyScale (2 * (T ^ 40)⁻¹) (2 * T))) *
              (Real.log P * radius7 P) + 2 * tailSum * Real.log P) := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [hProductIndexSumEq P, hcard]
          ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            ← Finset.mul_sum]
          ring
  have hSupWeightSumBound : slotDegree ≤ (∑ P ∈ Ps, Real.log P * radius7 P) * Real.sqrt (Fintype.card σ * N * z) := by
    refine le_trans hSlotLe4 (le_of_eq ?_)
    rw [hcard, Finset.sum_mul]
    refine Finset.sum_congr rfl fun P _ => ?_
    ring
  have hTPowSum : 20 * T ^ 4 * ∑ P ∈ Ps, Real.log P ≤ β / 2 := by
    have h1 := hLogSum9
    have hSevenLeC : 7 ≤ c := le_trans (by nlinarith only [Nat.zero_le degree17]) hc
    have h7 : T ^ 7 ≤ β := le_trans (pow_le_pow_right₀ hOneLeT24 hSevenLeC) hTPowLe17
    have h2 : 20 * T ^ 4 * ∑ P ∈ Ps, Real.log P ≤ 20 * T ^ 4 * (2 * T ^ 2) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h3 : 40 * T ^ 6 ≤ T ^ 7 / 2 := by
      have e : T ^ 7 = T * T ^ 6 := by ring
      have h6 : 0 < T ^ 6 := by positivity
      rw [e]; nlinarith only [h6, hT]
    linarith
  have hLogBetaGBounds : ∀ scale21 : InfiniteDepthScaling, scale21.T = T' → 0 ≤ Real.log (β * scale21.G) ∧ Real.log (β * scale21.G) ≤ 2 * T' := by
    intro scale21 hs
    have hOneLeG : 1 ≤ scale21.G := by linarith [scale21.hundred_le_T, scale21.threshold_le_half]
    refine ⟨Real.log_nonneg (one_le_mul_of_one_le_of_one_le hOneLeBeta10 hOneLeG), ?_⟩
    rw [Real.log_mul (by linarith) (by linarith)]
    have he1 : scale21.e ≤ 1 := le_trans scale21.power_bound (by rw [div_le_one (by linarith [scale21.hundred_le_T])]; linarith [scale21.hundred_le_T])
    have hLogGLeLogDiv : Real.log scale21.G ≤ Real.log (scale21.G / scale21.e) :=
      Real.log_le_log (by linarith) (le_div_self (by linarith) scale21.tPowInvPos he1)
    have hTT' : T ≤ T' := by rw [hT']; exact le_self_pow₀ hOneLeT24 (by norm_num)
    linarith [scale21.log_ratio_le_T]
  have hX := polylog_terms_le_half_N_beta (N := (N : ℝ)) (cardSigma := (Fintype.card σ : ℝ)) hT hT' hN hN2 hR hRPowLe2 hTPowLe17 hc (hLogBetaGBounds sc' hScalePrimeT).1
    (hLogBetaGBounds sc' hScalePrimeT).2 (hLogBetaGBounds scaleData3 hScaleT2).1 (hLogBetaGBounds scaleData3 hScaleT2).2 (by positivity) hCardLe55 hZNonneg3 hzLeT (by linarith) hr
  have hfin := weighted_error_budget_le hN hn hT hScaledTSqLeTPrime hε hZNonneg3 hzLeT hΛ hM hβ h0 hFirstBound15 hSecondBound16 hp' hY hSupWeightSumBound rfl rfl rfl
    hErrLe13 hTPowSum hX
  have eL : ∑ P ∈ Ps, Real.log P * ∑ α, (firstWeight2 α P + secondWeight2 α P - s α P * Real.log P) =
      ∑ P ∈ Ps, Real.log P * ∑ α, firstWeight2 α P + ∑ P ∈ Ps, Real.log P * ∑ α, secondWeight2 α P -
        ∑ P ∈ Ps, Real.log P * ∑ α, s α P * Real.log P := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have hWeightedErrorSumEq : ∑ P ∈ Ps, Real.log P * (β / T + 300 * ε * radius7 P * Real.sqrt z + radius7 P / T) =
      (∑ P ∈ Ps, Real.log P) * (β / T) + 300 * ε * Real.sqrt z * (∑ P ∈ Ps, Real.log P * radius7 P) +
        (∑ P ∈ Ps, Real.log P * radius7 P) / T := by
    calc ∑ P ∈ Ps, Real.log P * (β / T + 300 * ε * radius7 P * Real.sqrt z + radius7 P / T)
        = ∑ P ∈ Ps, (Real.log P * (β / T) + 300 * ε * Real.sqrt z * (Real.log P * radius7 P) +
            Real.log P * radius7 P / T) := Finset.sum_congr rfl fun P _ => by ring
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
            ← Finset.sum_div]
  rw [eL, hWeightedErrorSumEq]
  exact hfin

end ZeroEstimates.EntropyNormBounds
