module

public import AbcConjecture.Foundations.DiagonalArgument.RatedStatements

@[expose] public section

open Finset

namespace AbcFoundations.Spectral
open Diagonal

variable {X : Type} {a : X → ℤ} {Good Good' : (X → ℤ) → Prop} {J J' lo hi acc z b : ℕ}

theorem NormalForm.of_finset {ι : Type} (s : Finset ι) (h0 : Good 0) (hhi : 0 < hi) (hJ : #s ≤ J)
    (t : ι → X → ℤ) (h : ι → ℤ) (E Z : X → ℤ) (ht : ∀ j ∈ s, Good (t j) ∧ -(lo : ℤ) ≤ h j ∧ h j < hi)
    (H : ∀ x, (a x : ℚ) = ∑ j ∈ s, (2 : ℚ) ^ h j * t j x + E x / (2 : ℚ) ^ lo + (2 : ℚ) ^ hi * Z x ∧
      |(E x : ℚ) / (2 : ℚ) ^ lo| ≤ 1 / 2 ^ acc ∧ |Z x| ≤ 2 ^ z) : NormalForm a Good J lo hi acc z := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (α := s) (β := Fin J) (by simpa using hJ)
  have he := e.injective
  refine ⟨Function.extend e (fun j => t j) 0, Function.extend e (fun j => h j) 0, E, Z, fun j => ?_, fun x => ?_⟩
  · by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      simpa only [he.extend_apply] using ht i i.2
    · simpa [Function.extend_apply' _ _ _ hj, h0] using hhi
  · rw [← Fintype.sum_of_injective e he (fun i : s => (2 : ℚ) ^ h i * t i x) _
      (fun j hj => by simp [Function.extend_apply' _ _ _ hj]) fun i => by simp only [he.extend_apply],
      sum_coe_sort s fun i => (2 : ℚ) ^ h i * t i x]
    exact H x

private theorem abs_sum_mul_le {ι : Type} [Fintype ι] (s : Finset ι) (w : ι → ℝ) (t : ι → ℤ) {c B : ℝ} (hc : 0 ≤ c)
    (hw : ∀ j ∈ s, |w j| ≤ c) (hB : ((∑ j, |t j| : ℤ) : ℝ) ≤ B) : |∑ j ∈ s, w j * t j| ≤ c * B := by
  calc _ ≤ ∑ j ∈ s, c * |(t j : ℝ)| := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hw j hj) (abs_nonneg _))
    _ ≤ ∑ j, c * |(t j : ℝ)| := sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => by positivity
    _ ≤ c * B := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hB) hc

private theorem sum_split (h : Fin J → ℕ) (t : Fin J → ℤ) (lo hi : ℕ) :
    (2 : ℝ) ^ hi * ∑ j, (t j : ℝ) / 2 ^ h j =
      ∑ j with 0 < h j ∧ h j ≤ hi + lo, (2 : ℝ) ^ ((hi : ℤ) - h j) * t j + 2 ^ hi * ∑ j with h j = 0, (t j : ℝ) +
        ∑ j with hi + lo < h j, (2 : ℝ) ^ ((hi : ℤ) - h j) * t j := by
  simp only [mul_sum, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  have e : (2 : ℝ) ^ hi * (t j / 2 ^ h j) = 2 ^ ((hi : ℤ) - h j) * t j := by
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
    ring
  rw [e]
  split_ifs <;> first | omega | simp_all

private theorem entry_bounds {a Z : ℤ} {t : Fin J → ℤ} {h : Fin J → ℕ} (ha : |a| ≤ 2 ^ b)
    (ht : ∑ j, |t j| ≤ 2 ^ b) (hlo : acc + b + 1 ≤ lo) (hz : b + 2 ≤ z)
    (H : |(1 / 2 ^ hi : ℝ) * a - ∑ j, (t j : ℝ) / 2 ^ h j - Z| ≤ 1 / 2 ^ (hi + acc + 1)) :
    |(a : ℝ) - ∑ j with 0 < h j ∧ h j ≤ hi + lo, (2 : ℝ) ^ ((hi : ℤ) - h j) * t j -
      2 ^ hi * (Z + ∑ j with h j = 0, t j : ℤ)| ≤ 1 / 2 ^ acc ∧ |Z + ∑ j with h j = 0, t j| ≤ 2 ^ z := by
  have ht' : ((∑ j, |t j| : ℤ) : ℝ) ≤ 2 ^ b := by exact_mod_cast ht
  have ha' : |(a : ℝ)| ≤ 2 ^ b := by exact_mod_cast ha
  set M := ∑ j with 0 < h j ∧ h j ≤ hi + lo, (2 : ℝ) ^ ((hi : ℤ) - h j) * t j with hM
  set S := ∑ j with hi + lo < h j, (2 : ℝ) ^ ((hi : ℤ) - h j) * t j with hS
  set W := Z + ∑ j with h j = 0, t j with hW
  have hMle : |M| ≤ 2 ^ hi * 2 ^ b := abs_sum_mul_le _ _ t (by positivity) (fun j _ => by
    rw [abs_of_pos (by positivity), ← zpow_natCast]
    exact zpow_le_zpow_right₀ one_le_two (by omega)) ht'
  have hSle : |S| ≤ 1 / 2 ^ (acc + 1 + b) * 2 ^ b := abs_sum_mul_le _ _ t (by positivity) (fun j hj => by
    have := (mem_filter.1 hj).2
    rw [abs_of_pos (by positivity), one_div, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ one_le_two (by omega)) ht'
  have e : (a : ℝ) - M - 2 ^ hi * W =
      2 ^ hi * ((1 / 2 ^ hi : ℝ) * a - ∑ j, (t j : ℝ) / 2 ^ h j - Z) + S := by
    rw [mul_sub, mul_sub, sum_split h t lo hi, ← hM, ← hS, hW]
    push_cast
    field_simp
    ring
  have herr : |(a : ℝ) - M - 2 ^ hi * W| ≤ 1 / 2 ^ acc := by
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ hi)]
    refine (add_le_add (mul_le_mul_of_nonneg_left H (by positivity)) hSle).trans_eq ?_
    simp only [pow_add]
    field_simp
    norm_num
  refine ⟨herr, ?_⟩
  have h1 : (1 : ℝ) ≤ 2 ^ hi := one_le_pow₀ one_le_two
  have h2 : (1 : ℝ) ≤ 2 ^ b := one_le_pow₀ one_le_two
  have h3 : (1 : ℝ) / 2 ^ acc ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ one_le_two) (by positivity)
  have h4 : (2 : ℝ) ^ b * 2 ^ 2 ≤ 2 ^ z := by
    rw [← pow_add]
    exact pow_le_pow_right₀ one_le_two hz
  have h5 : 2 ^ hi * |(W : ℝ)| ≤ 2 ^ hi * (2 ^ b * 2 ^ 2) := by
    have h6 : |(2 : ℝ) ^ hi * W| ≤ |(a : ℝ)| + |M| + |(a : ℝ) - M - 2 ^ hi * W| := by
      have : (2 : ℝ) ^ hi * W = (a - M) - (a - M - 2 ^ hi * W) := by ring
      exact this.symm ▸ (abs_sub _ _).trans (add_le_add (abs_sub _ _) (this ▸ le_rfl))
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ hi)] at h6
    nlinarith
  exact_mod_cast (le_of_mul_le_mul_left h5 (by positivity)).trans h4

theorem normalForm_of_approx {X : Type} {a : X → ℤ} {Good : (X → ℤ) → Prop} (h0 : Good 0) {J J' lo hi acc z b : ℕ}
    (hhi : 0 < hi) (t : Fin J → X → ℤ) (ht : ∀ j, Good (t j)) (h : Fin J → ℕ) (Z : X → ℤ)
    (hb : ∀ x, |a x| ≤ 2 ^ b ∧ ∑ j, |t j x| ≤ 2 ^ b) (hlo : acc + b + 1 ≤ lo) (hz : b + 2 ≤ z) (hJ : J ≤ J')
    (H : ∀ x, |(1 / 2 ^ hi : ℝ) * a x - ∑ j, (t j x : ℝ) / 2 ^ h j - Z x| ≤ 1 / 2 ^ (hi + acc + 1)) :
    NormalForm a Good J' lo hi acc z := by
  set s : Finset (Fin J) := {j | 0 < h j ∧ h j ≤ hi + lo} with hs
  set W : X → ℤ := fun x => Z x + ∑ j with h j = 0, t j x with hW
  set E : X → ℤ := fun x => 2 ^ lo * (a x - 2 ^ hi * W x) - ∑ j ∈ s, 2 ^ (hi + lo - h j) * t j x with hE
  have hEq : ∀ x, (E x : ℚ) / 2 ^ lo = a x - ∑ j ∈ s, (2 : ℚ) ^ ((hi : ℤ) - h j) * t j x - 2 ^ hi * W x := fun x => by
    have : ∑ j ∈ s, (2 : ℚ) ^ (hi + lo - h j) * t j x = 2 ^ lo * ∑ j ∈ s, (2 : ℚ) ^ ((hi : ℤ) - h j) * t j x := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj => ?_
      have := (mem_filter.1 hj).2
      rw [← mul_assoc, ← zpow_natCast, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
      congr 2
      omega
    rw [div_eq_iff (by positivity), hE]
    push_cast
    rw [this]
    ring
  refine NormalForm.of_finset s h0 hhi ((card_le_univ s).trans (by simpa using hJ)) t (fun j => hi - h j) E W
    (fun j hj => ?_) fun x => ?_
  · have := (mem_filter.1 hj).2
    exact ⟨ht j, by omega, by omega⟩
  · obtain ⟨h1, h2⟩ := entry_bounds (hb x).1 (hb x).2 hlo hz (H x)
    rw [hEq]
    refine ⟨by ring, ?_, h2⟩
    rw [← Rat.cast_le (K := ℝ)]
    push_cast at h1 ⊢
    simpa only [hW, Int.cast_add, Int.cast_sum] using h1

theorem NormalForm.collect {X : Type} {a : X → ℤ} {Good Good' : (X → ℤ) → Prop} {J lo hi acc z : ℕ}
    (hsum : ∀ (t : Fin J → X → ℤ) (s : Finset (Fin J)), (∀ j, Good (t j)) → Good' (∑ j ∈ s, t j))
    (h : NormalForm a Good J lo hi acc z) : NormalForm a Good' (lo + hi) lo hi acc z := by
  obtain ⟨t, h, E, Z, ht, H⟩ := h
  let g : Fin J → Fin (lo + hi) := fun j => ⟨(h j + lo).toNat, by have := (ht j).2; omega⟩
  refine ⟨fun e => ∑ j with g j = e, t j, fun e => (e : ℤ) - lo, E, Z,
    fun e => ⟨hsum t _ fun j => (ht j).1, by simp, by simp only; omega⟩, fun x => ?_⟩
  have : ∑ e : Fin (lo + hi), (2 : ℚ) ^ ((e : ℤ) - lo) * (∑ j with g j = e, t j) x = ∑ j, (2 : ℚ) ^ h j * t j x := by
    rw [← sum_fiberwise univ g]
    refine sum_congr rfl fun e _ => ?_
    rw [Finset.sum_apply, Int.cast_sum, mul_sum]
    refine sum_congr rfl fun j hj => ?_
    obtain rfl := (mem_filter.1 hj).2
    have := (ht j).2
    congr 2
    simp only [g]
    omega
  rw [this]
  exact H x

end AbcFoundations.Spectral
