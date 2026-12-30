module
public import AbcConjecture.NumberFields.BinaryForm.ConstantsStatement

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.BinaryForm
open Finset

private theorem geom_sum_le (d : ℝ) (hd : 1 ≤ d) (n : ℕ) :
    (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) ≤ (d - 7 / 8) * (8 * d) ^ (n + 1) := by
  induction n with
  | zero => simp; nlinarith
  | succ n ih =>
    rw [sum_range_succ, mul_add]
    have hx : 0 ≤ (8 * d) ^ (n + 1) := by positivity
    have hpow : (8 * d) ^ (n + 1 + 1) = (8 * d) ^ (n + 1) * (8 * d) := pow_succ _ _
    rw [hpow]
    nlinarith

private theorem coeff_le (d K κ : ℝ) (hd : 1 ≤ d) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (n : ℕ) :
    d * (K + κ) + (d - 1) * ∑ i ∈ range (n + 1), (8 * d) ^ (i + 1) * (K + κ + 1) ≤
      (8 * d) ^ (n + 1) * (K + κ + 1) * (d - 3 / 4) := by
  rw [← sum_mul]
  have hg := geom_sum_le d hd n
  have hE : 0 ≤ K + κ + 1 := by linarith
  have hx : 8 * d ≤ (8 * d) ^ (n + 1) := le_self_pow₀ (by linarith) (by omega)
  nlinarith [mul_le_mul_of_nonneg_right hg hE, mul_le_mul_of_nonneg_right hx hE]

private theorem scale_le_calcSize (s m κ d q t : ℕ) (hd : 1 ≤ d) (hq : 3 ≤ q) :
    10 * d * (2 * leadPow q m + 9 * d * q) ≤ calcSize s m κ d q t := by
  have hr : 1 ≤ maxOrder q t ^ 4 := Nat.one_le_pow _ _ (by unfold maxOrder; positivity)
  have hE : 1 ≤ stepBase q s (lenParam s q t) m κ := by unfold stepBase; omega
  have hx : 8 * d ≤ (8 * d) ^ (d + 1) := Nat.le_self_pow (by omega) _
  have hG : d ≤ stageExp d q s (lenParam s q t) m κ (d + 1) := by
    simp only [stageExp]; nlinarith
  unfold calcSize sizeBound
  set X := clearExp s (lenParam s q t) m + aExp q s (lenParam s q t) m
  set K' := leadPow q m
  set G := stageExp d q s (lenParam s q t) m κ (d + 1)
  set R := maxOrder q t ^ 4
  have h1 : 2 * K' + 9 * d * q ≤ 10 * q * (K' + X + G) := by nlinarith
  calc 10 * d * (2 * K' + 9 * d * q) ≤ 10 * d * (10 * q * (K' + X + G)) := by gcongr
    _ = 100 * d * q * 1 * (K' + X + G) := by ring
    _ ≤ 100 * d * q * R * (K' + X + G) := by gcongr
    _ = _ := by simp only [X]; ring

private theorem pointWeight_glueWeight (q t : ℕ) (hq : 3 ≤ q) (h o A J : ℝ) (w : Letter (maxOrder q t) → ℝ)
    (hJ : 0 < J) (hh : 0 < h) (ho : 0 ≤ o) :
    0 ≤ pointWeight q (maxOrder q t) (glueWeight q (maxOrder q t) h o A J w) ∧
      pointWeight q (maxOrder q t) (glueWeight q (maxOrder q t) h o A J w) ≤ (h + o) / J := by
  have hr : (0 : ℝ) < maxOrder q t := by unfold maxOrder; push_cast; positivity
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  simp only [pointWeight, glueWeight]
  simp
  refine ⟨?_, ?_⟩
  · exact Or.inl (by positivity)
  have hβ : (maxOrder q t : ℝ) * ((q * h - A + o) / (maxOrder q t * J)) = (q * h - A + o) / J := by
    field_simp
  rw [hβ, ← add_div, div_div, div_le_div_iff₀ (by positivity) hJ]
  nlinarith [mul_nonneg (mul_nonneg ho hJ.le) (by linarith : (0 : ℝ) ≤ q - 2)]

theorem sizeGapAtPositiveStage_holds : SizeGapAtPositiveStage := by
  intro d q t s m κ h o A w hd hq hh ho hdo _ _ j hj1 hjd
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hJ : 0 < scaleOf d q m h := by unfold scaleOf; positivity
  obtain ⟨hpw0, hpw⟩ := pointWeight_glueWeight q t hq h o A (scaleOf d q m h) w hJ hh ho
  have hk : 10 * (d : ℝ) * (2 * (leadPow q m : ℝ) + 9 * d * q) ≤ (calcSize s m κ d q t : ℝ) := by
    exact_mod_cast scale_le_calcSize s m κ d q t hd hq
  simp only [stageSize, stageExp, stepBase]
  push_cast
  set J := scaleOf d q m h with hJdef
  set χ := pointWeight q (maxOrder q t) (glueWeight q (maxOrder q t) h o A J w)
  set K := (aExp q s (lenParam s q t) m : ℝ)
  set k := (calcSize s m κ d q t : ℝ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  have hκ : (0 : ℝ) ≤ κ := Nat.cast_nonneg _
  set G := (8 * (d : ℝ)) ^ (i + 1) * (K + κ + 1)
  have hC := coeff_le d K κ hd' hK hκ i
  have hC0 : 0 ≤ d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) := by
    have : 0 ≤ ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1) :=
      sum_nonneg fun x _ => by positivity
    have : (0 : ℝ) ≤ d - 1 := by linarith
    positivity
  refine ⟨mul_nonneg hC0 hpw0, ?_⟩
  have hG : 8 ≤ G := by
    have h8 : 8 * (d : ℝ) ≤ (8 * d) ^ (i + 1) := le_self_pow₀ (by linarith) (by omega)
    have : 1 ≤ K + κ + 1 := by linarith
    nlinarith
  have hJk : J ≤ h * k := by
    rw [hJdef, scaleOf]
    nlinarith [mul_le_mul_of_nonneg_right hk hh.le]
  have hk0 : 0 < k := by
    have : 0 < 10 * (d : ℝ) * (2 * (leadPow q m : ℝ) + 9 * d * q) := by
      have : (3 : ℝ) ≤ q := by exact_mod_cast hq
      positivity
    linarith
  have hkJ : 1 / k ≤ h / J := by
    rw [div_le_div_iff₀ hk0 hJ]
    linarith
  have hsize : (d * (K + κ) + (d - 1) * ∑ x ∈ range (i + 1), (8 * (d : ℝ)) ^ (x + 1) * (K + κ + 1)) * χ ≤
      G * (d - 3 / 4) * ((h + o) / J) :=
    mul_le_mul hC hpw hpw0 (by nlinarith)
  have key : G * (d - 3 / 4) * (h + o) + h ≤ G * (d * (h - o)) := by
    nlinarith [mul_le_mul_of_nonneg_left hdo (by linarith : (0 : ℝ) ≤ G), mul_nonneg (by linarith : (0 : ℝ) ≤ G) ho,
      mul_nonneg (by linarith : (0 : ℝ) ≤ G - 2) hh.le]
  calc _ ≤ G * (d - 3 / 4) * ((h + o) / J) + h / J := add_le_add hsize hkJ
    _ = (G * (d - 3 / 4) * (h + o) + h) / J := by ring
    _ ≤ G * (d * (h - o)) / J := div_le_div_of_nonneg_right key hJ.le
    _ = G * (d * (h - o) / J) := by ring

end AbcNumberFields.BinaryForm
