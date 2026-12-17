import Conjectures.Asides.Xkcd2529Estimator

/-! # Additive error of the truncated sum of polynomial estimates -/

namespace MarbleWalk.Approx
open Finset
noncomputable section

def approximation (N k m : ℕ) (B : ℕ → ℝ) (d : ℕ → ℕ) :=
  ∑ h ∈ range k, if h < m then 1 else estimate N k h (B h) (d h)

def early (N k m : ℕ) :=
  (m:ℝ) * (2 * Real.exp (-(groups k (m-1) : ℝ) /
      (24 * ((space (2*(N*m+2))).card : ℝ))))

theorem early_error {N k m : ℕ} (hN : 0 < N) (hm : 2 ≤ m) :
    ∑ i ∈ range m, lowerTail N k i ≤ early N k m := by
  have h := exponential_lower_tail hN (show 0 < m-1 by omega) k
  rw [show m-1+1 = m by omega] at h
  rw [early,← nsmul_eq_mul]
  conv_rhs => lhs; rw [← card_range m]
  refine sum_le_card_nsmul _ _ _ fun i hi => le_trans ?_ h
  rw [lowerTail,lowerTail,C_eq,C_eq]
  have := mem_range.mp hi
  apply div_le_div_of_nonneg_right _ (count_pos _).le
  refine Nat.cast_le.mpr (card_le_card ?_)
  intro w hw
  obtain ⟨hw,hv⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨hw,by omega⟩

/-- A finite certificate. The cap can be any proved upper bound for
the number of rich lines and extra polynomial degrees are harmless. -/
theorem accuracy {N k m : ℕ} (hN : 0 < N) (hm : 2 ≤ m) (hk : m ≤ k)
    {B : ℕ → ℝ} {d : ℕ → ℕ} {z : ℝ}
    (hb : ∀ h, m ≤ h → h < k → 1 < B h)
    (hd : ∀ h, m ≤ h → h < k → degree (B h) z (h+1) ≤ d h)
    (hu : ∀ h, m ≤ h → h < k → ∀ w, SAW (N*k) w → (R N k h w:ℝ) ≤ B h) :
    |approximation N k m B d - mean N k| ≤ early N k m + Real.exp (-z)/2 := by
  let e (i : ℕ) := if i < m then lowerTail N k i else 0
  have es : ∑ i ∈ range k, e i ≤ early N k m := by
    unfold e
    rw [← sum_filter,show (range k).filter (fun i => i < m) = range m by
      ext i; simp only [mem_filter,mem_range];omega]
    exact early_error hN hm
  rw [approximation,tail_sum,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans _ (add_le_add es (sum_error z k))
  rw [← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have h := mem_range.mp hi
  unfold e
  split
  · rw [sub_sub_cancel,abs_of_nonneg (lowerTail_nonneg _ _ _)]
    exact le_add_of_nonneg_right (by unfold error;positivity)
  rename_i hn
  rw [zero_add]
  have hi' := not_lt.mp hn
  exact estimate_error hN (by omega) i (hb i hi' h) (hd i hi' h) (hu i hi' h)

end
end MarbleWalk.Approx
