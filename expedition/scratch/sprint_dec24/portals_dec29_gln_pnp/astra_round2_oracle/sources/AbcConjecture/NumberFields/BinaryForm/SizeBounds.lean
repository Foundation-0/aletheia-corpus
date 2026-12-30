module
public import AbcConjecture.NumberFields.BinaryForm.ConstantsStatement

@[expose] public section

namespace AbcNumberFields.BinaryForm

namespace SizeFacts

theorem add_le_mul_add_one {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by
  nlinarith

theorem stageExp_le_add {d q s l m κ j : ℕ} (hq : 1 ≤ q) (hd : 1 ≤ d) (hj : j ≤ d + 1) :
    stageExp d q s l m κ j ≤ aExp q s l m + stageExp d q s l m κ (d + 1) := by
  cases j with
  | zero =>
    have h : leadExp s l m ≤ leadPow q m * leadExp s l m :=
      Nat.le_mul_of_pos_left _ (by unfold leadPow; positivity)
    simp only [stageExp, aExp]
    omega
  | succ i =>
    have h : (8 * d) ^ (i + 1) ≤ (8 * d) ^ (d + 1) := Nat.pow_le_pow_right (by omega) hj
    simp only [stageExp]
    exact le_add_left (Nat.mul_le_mul_right _ h)

theorem le_stageExp_last {d q s l m κ : ℕ} (hd : 1 ≤ d) : 8 * d ≤ stageExp d q s l m κ (d + 1) := by
  have h₁ : 8 * d ≤ (8 * d) ^ (d + 1) := Nat.le_self_pow (by omega) _
  have h₂ : 1 ≤ stepBase q s l m κ := by unfold stepBase; omega
  simp only [stageExp]
  calc 8 * d ≤ (8 * d) ^ (d + 1) := h₁
    _ ≤ (8 * d) ^ (d + 1) * stepBase q s l m κ := Nat.le_mul_of_pos_right _ h₂

end SizeFacts

open SizeFacts in
theorem sizeFacts : SizeFacts := by
  intro s m κ d q t hd hq
  have hr : 18 ≤ maxOrder q t := by unfold maxOrder; nlinarith
  have hl : 5 * s + 2 ≤ lenParam s q t := by
    have h : 5 ≤ 6 * (t + 1) * (q + 1) := by nlinarith
    have h' := Nat.mul_le_mul_right (s + 1) h
    unfold lenParam
    omega
  have hK : 12 ≤ leadPow q m := by unfold leadPow; nlinarith
  have hlast := le_stageExp_last (q := q) (s := s) (l := lenParam s q t) (m := m) (κ := κ) hd
  have hC : calcSize s m κ d q t = 100 * d * q * maxOrder q t ^ 4 *
      (leadPow q m + clearExp s (lenParam s q t) m + aExp q s (lenParam s q t) m +
        stageExp d q s (lenParam s q t) m κ (d + 1)) := rfl
  generalize maxOrder q t = r at hr hC ⊢
  generalize lenParam s q t = l at hl hC hlast ⊢
  generalize hS : leadPow q m + clearExp s l m + aExp q s l m + stageExp d q s l m κ (d + 1) = S at hC
  have hSK : leadPow q m + stageExp d q s l m κ (d + 1) ≤ S := by omega
  have hSj : ∀ j ≤ d, stageExp d q s l m κ j ≤ S := fun j hj => by
    have := stageExp_le_add (s := s) (l := l) (m := m) (κ := κ) (by omega : 1 ≤ q) hd (by omega : j ≤ d + 1)
    omega
  have hr4 : r ^ 2 + 10 ≤ r ^ 4 := by nlinarith [pow_le_pow_left₀ (by omega : 0 ≤ 18) hr 2]
  generalize hR : r ^ 4 = R at hC hr4 ⊢
  have hS1 : 1 ≤ S := by omega
  have hR1 : 1 ≤ R := by omega
  have hdq : 1 ≤ d * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hqR : 1 ≤ q * R := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hP : 100 * R ≤ 100 * d * q * R := by
    rw [show 100 * d * q * R = 100 * R * (d * q) by ring]; exact Nat.le_mul_of_pos_right _ hdq
  have hPd : 100 * d ≤ 100 * d * q * R := by
    rw [show 100 * d * q * R = 100 * d * (q * R) by ring]; exact Nat.le_mul_of_pos_right _ hqR
  have hPq : 100 * d * q ≤ 100 * d * q * R := Nat.le_mul_of_pos_right _ hR1
  have hPS : 100 * d * q * R ≤ calcSize s m κ d q t := by rw [hC]; exact Nat.le_mul_of_pos_right _ hS1
  have hSC : S ≤ calcSize s m κ d q t := by rw [hC]; exact Nat.le_mul_of_pos_left _ (by nlinarith)
  refine ⟨fun j hj => (hSj j hj).trans hSC, ?_, by omega, by omega, ?_, ?_, by omega, hl, ?_⟩
  · simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  · have : m + 1 ≤ leadPow q m := by unfold leadPow; nlinarith
    omega
  · have h := add_le_mul_add_one (a := 100 * d * q * R) (b := S) (by nlinarith) hS1
    rw [← hC] at h
    nlinarith
  · have h : 100 * d * q * R * (leadPow q m + 8 * d) ≤ calcSize s m κ d q t := by
      rw [hC]; exact Nat.mul_le_mul_left _ (by omega)
    nlinarith
