import Erdos1183.GrowthRatio

/-! The geometric comparison is used twice. The entire bill fits a
fraction of the current prime budget. Earlier bills are negligible
even compared with a single active scalar. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Design

theorem sum_doubling (f : ℕ → ℕ)
    (h : ∀ i j, i < j → 0 < f i → 0 < f j → 2*f i ≤ f j) (n : ℕ) :
    ∑ i ∈ range n, f i = 0 ∨
    ∃ j < n, 0 < f j ∧ ∑ i ∈ range n, f i ≤ 2*f j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    by_cases hh : 0 < f n
    · right
      refine ⟨n,by omega,hh,?_⟩
      rcases ih with ht|⟨i,hi,hp,hs⟩
      · omega
      have := h i n hi hp hh
      omega
    · rw [show f n = 0 by omega,add_zero]
      rcases ih with ht|⟨i,hi,hp,hs⟩
      · exact Or.inl ht
      exact Or.inr ⟨i,by omega,hp,hs⟩

def Sound (H : ℕ) := ∀ i ≥ H, 0 < i ∧ 16384*fee i ≤ budget i ∧
  ∀ j > i, Mark i → Mark j → fee i*2^62 ≤ fee j

theorem sound : ∀ᶠ H in atTop, Sound H := by
  obtain ⟨k,hk⟩ := eventually_atTop.1
    ((eventually_gt_atTop 0).and (paid_soon.and fee_growth))
  filter_upwards [eventually_ge_atTop k] with H h
  exact fun _ hi => hk _ (h.trans hi)

variable {H : ℕ}

theorem on_of_pos (hp : 0 < invoice H i) : On H i ∧ invoice H i = fee i := by
  unfold invoice at *
  split at hp
  · rename_i h
    exact ⟨h,by rw [ite_eq_left h]⟩
  · omega

namespace Sound
variable (v : Sound H)
include v

theorem sum_case (n : ℕ) : ∑ i ∈ range n, invoice H i = 0 ∨
    ∃ j < n, On H j ∧ ∑ i ∈ range n, invoice H i ≤ 2*fee j := by
  have hm (i j : ℕ) (he : i < j) (hi : 0 < invoice H i) (hj : 0 < invoice H j) :
      2*invoice H i ≤ invoice H j := by
    obtain ⟨⟨hh,ha⟩,ei⟩ := on_of_pos hi
    obtain ⟨⟨_,hb⟩,ej⟩ := on_of_pos hj
    rw [ei,ej,mul_comm]
    exact (Nat.mul_le_mul_left _ (by decide : 2 ≤ 2^62)).trans ((v _ hh).2.2 j he ha hb)
  rcases sum_doubling (invoice H) hm n with h|⟨j,hj,hp,hs⟩
  · exact Or.inl h
  obtain ⟨ht,he⟩ := on_of_pos hp
  exact Or.inr ⟨j,hj,ht,he ▸ hs⟩


theorem earlier (hi : Mark i) : (∑ j ∈ range i, invoice H j)*2^61 ≤ fee i := by
  rcases v.sum_case i with he|⟨j,hj,⟨hh,ht⟩,hs⟩
  · rw [he,zero_mul]; exact Nat.zero_le _
  refine (Nat.mul_le_mul_right _ hs).trans ?_
  rw [mul_comm 2,mul_assoc,← pow_succ']
  exact (v _ hh).2.2 i hj ht hi

theorem total (i : ℕ) : 8192*(∑ j ∈ range (i+1), invoice H j) ≤ budget i := by
  rcases v.sum_case (i+1) with he|⟨j,hj,⟨hh,_⟩,hs⟩
  · rw [he,mul_zero]; exact Nat.zero_le _
  have hn := v _ hh
  have hb : budget j ≤ budget i :=
    target_mono (group_mono hn.1 (Nat.le_of_lt_succ hj))
  refine (Nat.mul_le_mul_left _ hs).trans ?_
  rw [← mul_assoc]
  exact hn.2.1.trans hb

end Sound
end Design
end
end Erdos1183.Growth
