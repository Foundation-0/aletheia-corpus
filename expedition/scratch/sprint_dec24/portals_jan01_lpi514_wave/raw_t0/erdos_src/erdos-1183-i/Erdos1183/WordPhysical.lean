import Erdos1183.WordKey
import Erdos1183.WordDigits

/-! On equal W labels the exact displacement is a sum over just
the unresolved slots. Above the largest change even the integer
quotients agree. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits

namespace Layout

variable {U : Layout} {a b c e i j k H : ℕ} {x y : ℤ}


def hidden (U : Layout) (H e : ℕ) := (range H).filter fun i => e ≤ i ∧ U.P i ≠ 1

@[simp] theorem mem_hidden : i ∈ U.hidden H e ↔ i < H ∧ e ≤ i ∧ U.P i ≠ 1 := by
  simp [hidden]

theorem outside (h : U.W H e x = U.W H e y) (hi : i < H) (hn : i ∉ U.hidden H e) :
    U.val i x = U.val i y := by
  by_cases he : i < e
  · exact (w_eq.mp h).val i (Nat.zero_le _) hi he
  have hp : U.P i = 1 := by
    by_contra hp
    exact hn (mem_hidden.mpr ⟨hi,by omega,hp⟩)
  simp [val,Digits.read,hp]

theorem physical (h : U.W H e x = U.W H e y) :
    x-y = ∑ i ∈ U.hidden H e, U.diff x y i := by
  have hh := w_eq.mp h
  have ht := telescope (fun i => hh.raw i (Nat.zero_le _))
  rw [hh.top,sub_self,mul_zero,add_zero] at ht
  apply ht.trans
  symm
  apply sum_subset (filter_subset ..)
  intro i hi hn
  rw [diff,outside h (mem_range.mp hi) hn,sub_self,mul_zero]

theorem upper (h : U.W H e x = U.W H e y) (hi : i ≤ H)
    (hq : ∀ j ∈ U.hidden H e, i ≤ j → U.diff x y j = 0) : U.Q i x = U.Q i y := by
  have hh := w_eq.mp h
  have ht := telescope (fun k hk => hh.raw k (Nat.zero_le _) (lt_of_lt_of_le hk hi))
  have hv := telescope (fun k => hh.raw k (Nat.zero_le _))
  rw [hh.top,sub_self,mul_zero,add_zero] at hv
  have hs : ∑ k ∈ range i, U.diff x y k = ∑ k ∈ range H, U.diff x y k := by
    apply sum_subset (range_mono hi)
    intro k hk hn
    by_cases hm : k ∈ U.hidden H e
    · exact hq k hm (by simpa using hn)
    rw [diff,outside h (mem_range.mp hk) hm,sub_self,mul_zero]
  rw [hs,← hv] at ht
  have hz : (U.D i:ℤ)*(U.Q i x-U.Q i y) = 0 := by omega
  have hd : (0:ℤ) < U.D i := by exact_mod_cast U.pos i
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hd.ne')

end Layout
end
end Erdos1183.Word
