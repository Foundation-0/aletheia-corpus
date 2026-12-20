namespace LevelTest

theorem level_one_of_gap {β κ t qa ca C σS σa c1 k1 σ1 : Int}
    (hβ : 0 < β) (ht1 : 1 ≤ t)
    (hca : ca = β * qa + t * κ) (htri : ca + t ≤ β)
    (hE : β * σa = t * σS + ca * C) (hσa : C - 1 ≤ σa) (hσS : σS ≤ C - 2) (hβS : β ≤ σS)
    (hc1 : κ = β * k1 + c1) (hc10 : 0 ≤ c1) (hc1β : c1 < β)
    (hb1 : β * σ1 = σS + c1 * C) (hσ1 : σ1 ≤ C - 1)
    (hrec : ∀ ℓ q : Int, 1 ≤ ℓ → ℓ < t → 0 ≤ β * q + ℓ * κ → β * q + ℓ * κ ≤ ca → False) :
    t = 1 := by
  by_cases ht2 : t = 1
  · exact ht2
  exfalso
  have ht2 : 2 ≤ t := by omega
  have hC : 3 ≤ C := by omega
  -- Step 1: ca = β - t
  have hca_eq : ca = β - t := by
    by_cases hlt : ca ≤ β - t - 1
    · exfalso
      have p1 : t * σS ≤ t * (C - 2) := Int.mul_le_mul_of_nonneg_left hσS (by omega)
      have p2 : ca * C ≤ (β - t - 1) * C := Int.mul_le_mul_of_nonneg_right hlt (by omega)
      have p3 : β * (C - 1) ≤ β * σa := Int.mul_le_mul_of_nonneg_left hσa (by omega)
      have e1 : t * (C - 2) = t * C - 2 * t := by grind
      have e2 : (β - t - 1) * C = β * C - t * C - C := by grind
      have e3 : β * (C - 1) = β * C - β := by grind
      omega
    · omega
  -- Step 2: t * σS ≥ t * C - β and β ≥ 2 t
  have hkey : t * C - β ≤ t * σS := by
    have p3 : β * (C - 1) ≤ β * σa := Int.mul_le_mul_of_nonneg_left hσa (by omega)
    have e2 : (β - t) * C = β * C - t * C := by grind
    have e3 : β * (C - 1) = β * C - β := by grind
    rw [hca_eq] at hE; omega
  have hβ2t : 2 * t ≤ β := by
    have p1 : t * σS ≤ t * (C - 2) := Int.mul_le_mul_of_nonneg_left hσS (by omega)
    have e1 : t * (C - 2) = t * C - 2 * t := by grind
    omega
  -- Step 3: c1 ≠ β - 1
  have hc1ne : c1 ≠ β - 1 := by
    intro hc
    have p2 : β * σ1 ≤ β * (C - 1) := Int.mul_le_mul_of_nonneg_left hσ1 (by omega)
    rw [hc] at hb1
    have e4 : (β - 1) * C = β * C - C := by grind
    have e3 : β * (C - 1) = β * C - β := by grind
    have hS' : σS ≤ C - β := by omega
    have p1 : t * σS ≤ t * (C - β) := Int.mul_le_mul_of_nonneg_left hS' (by omega)
    have e1 : t * (C - β) = t * C - t * β := by grind
    have p5 : 2 * β ≤ t * β := Int.mul_le_mul_of_nonneg_right ht2 (by omega)
    omega
  -- Step 4: record at ℓ = 1 gives c1 > β - t
  have hc1gt : β - t < c1 := by
    by_cases h : c1 ≤ β - t
    · exfalso
      apply hrec 1 (-k1) (by omega) (by omega)
      · have e : β * (-k1) + 1 * κ = c1 := by rw [hc1]; grind
        omega
      · have e : β * (-k1) + 1 * κ = c1 := by rw [hc1]; grind
        omega
    · omega
  -- Step 5: n := β - c1 ∈ [2, t - 1]; ℓ0 := (β - 1) / n
  generalize hn : β - c1 = n at *
  have hn2 : 2 ≤ n := by omega
  have hnt : n < t := by omega
  have hdm : (β - 1) % n + n * ((β - 1) / n) = β - 1 := by rw [Int.emod_def]; omega
  have hm0 := Int.emod_nonneg (β - 1) (show n ≠ 0 by omega)
  have hmlt := Int.emod_lt_of_pos (β - 1) (show 0 < n by omega)
  generalize (β - 1) / n = ℓ0 at *
  generalize (β - 1) % n = ρ at *
  -- β - 1 = ρ + n * ℓ0, 0 ≤ ρ < n
  have hℓ0 : 1 ≤ ℓ0 := by
    by_cases h : ℓ0 ≤ 0
    · have : n * ℓ0 ≤ n * 0 := Int.mul_le_mul_of_nonneg_left h (by omega)
      omega
    · omega
  by_cases hcase : ℓ0 < t
  · -- record at ℓ0 with value β - ℓ0 * n
    have hval : β * (1 - ℓ0 * k1 - ℓ0) + ℓ0 * κ = β - ℓ0 * n := by
      rw [hc1]; have : c1 = β - n := by omega
      rw [this]; grind
    have hle : ℓ0 * n ≤ β - 1 := by
      have : ℓ0 * n = n * ℓ0 := Int.mul_comm _ _
      omega
    by_cases hsmall : t ≤ ℓ0 * n
    · exact hrec ℓ0 (1 - ℓ0 * k1 - ℓ0) hℓ0 hcase (by omega) (by omega)
    · have : ℓ0 * n = n * ℓ0 := Int.mul_comm _ _
      omega
  · -- ℓ0 ≥ t: then t * n ≤ β - 1, and β ∣ t * (n - 1) with 0 < t*(n-1) < β
    have htn : t * n ≤ ℓ0 * n := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have hcomm : ℓ0 * n = n * ℓ0 := Int.mul_comm _ _
    have hdiv : t * n - t = β * (qa + t * k1 + t - 1) := by
      have hc1' : c1 = β - n := by omega
      rw [hca_eq, hc1, hc1'] at hca
      grind
    have hpos : 1 ≤ t * n - t := by
      have : 2 * t ≤ t * n := by
        have := Int.mul_le_mul_of_nonneg_left hn2 (show 0 ≤ t by omega)
        rw [Int.mul_comm t 2] at this; omega
      omega
    generalize qa + t * k1 + t - 1 = Q at hdiv
    by_cases hQ : 1 ≤ Q
    · have : β * 1 ≤ β * Q := Int.mul_le_mul_of_nonneg_left hQ (by omega)
      omega
    · have : β * Q ≤ β * 0 := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
      omega

end LevelTest
