import Erdos1183.GrowthInputs

/-! The actual class length is integral and depends on the slow
dyadic tier and the chosen fast class. -/
namespace Erdos1183.Growth
open Finset Filter
open scoped Classical
noncomputable section

variable {a b c d e h i j k l m n p q r s t u x y : ℕ}

open Erdos1183.Near.Schedule

namespace Design
open Slot Word
open Word.Layout.Rows

def cap (U : Layout) (i w : ℕ) (k : (channels (group i)).Class) :=
  lg (factor U i w * (channels (group i)).U k) - bits i

structure Length (s i d n : ℕ) : Prop where
  early : 2^i ≤ 2*s
  late : s ≤ 4*2^i
  above : s+budget i ≤ lg d
  below : lg d ≤ s+2^(i/8)
  lower : 2^s * 2^bits i ≤ n
  upper : n ≤ 2^s * 2^(bits i+1)

theorem length (hi : 32 ≤ i) (hb : budget i ≤ 2^(i/32))
    (hd : 2^(2^i) ≤ d) (hu : d < 2^(2^(i+1)+1))
    (hn : 0 < n) (hs : n*2^budget i ≤ d)
    (hl : d ≤ n*2^(1+2^(i/32))) :
    Length (lg n - bits i) i d n := by
  have h₁ := le_lg hd
  have h₂ := lg_le hu
  rw [pow_succ] at h₂
  have h₃ : lg n+budget i ≤ lg d := by
    apply le_lg
    rw [pow_add]
    exact (Nat.mul_le_mul_right _ (lg_lo hn)).trans hs
  have h₄ : lg d ≤ lg n+(1+2^(i/32)) := by
    apply lg_le
    rw [add_right_comm, pow_add]
    exact hl.trans_lt (Nat.mul_lt_mul_of_pos_right (lg_hi n) (by positivity))
  have h₅ : 2^(i/32)*4 ≤ 2^(i/8) := by
    rw [show (4:ℕ) = 2^2 by decide,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₆ : 2^(i/8)*2 ≤ 2^i := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₇ : 0 < 2^(i/32) := by positivity
  have h₈ : bits i ≤ budget i := Nat.div_le_self _ _
  have h₉ : bits i ≤ lg n := by omega
  refine ⟨by omega,by omega,by omega,by omega,?_,?_⟩
  · rw [← pow_add,Nat.sub_add_cancel h₉]; exact lg_lo hn
  · rw [← pow_add,← add_assoc,Nat.sub_add_cancel h₉]; exact (lg_hi _).le
end Design
end
end Erdos1183.Growth
