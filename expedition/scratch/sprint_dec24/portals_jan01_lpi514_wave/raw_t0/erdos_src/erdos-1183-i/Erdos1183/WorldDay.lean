import Erdos1183.WorldCover
import Erdos1183.WorldCheap

/-! Index sign and correction epochs separately. The first index of
a fresh sign table need not equal the current correction height. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {A B D U V x y : ℕ}
variable {K : Type} {q : Ray} {r : Record}
variable {p e : ℕ}

abbrev day (P : World) := first P.B
def beginSign (P : World) : ℕ → ℕ
  | 0 => P.B+1
  | n+1 => assign (P.day n)

theorem day_next (P : World) (n : ℕ) : P.day (n+1) = nextEpoch (P.day n) := rfl
theorem day_pos (P : World) (n : ℕ) : P.B < P.day n := first_ge ..
theorem day_mono (P : World) : StrictMono P.day := first_strict P.B

theorem starts (hi : P.B < i) : P.beginSign n ≤ i ↔ n ≤ reveal P.B i := by
  cases n with
  | zero => exact iff_of_true hi (Nat.zero_le _)
  | succ n =>
    change assign (first P.B n) ≤ i ↔ n < reveal P.B i
    exact not_lt.symm.trans ((not_congr reveal_iff.symm).trans not_le)

theorem begin_early (P : World) (n : ℕ) : P.B < P.beginSign n := by
  cases n with
  | zero => exact Nat.lt_succ_self _
  | succ n =>
    have h₀ := P.day_pos n
    have hh := P.ahead _ h₀
    rw [epoch_first] at hh
    exact h₀.trans ((assigned_here _ _).trans_le (assign_mono hh))

theorem begin_day (P : World) (n : ℕ) : P.day n ≤ P.beginSign n :=
  calc
    _ ≤ sign P.B (P.beginSign n) :=
      (P.day_mono.monotone ((starts (P.begin_early n)).mp le_rfl))
    _ ≤ _ := (P.ahead _ (P.begin_early n)).trans (epoch_le (P.begin_early n))

theorem begin_mono (P : World) : Monotone P.beginSign := by
  intro n m h
  exact (starts (P.begin_early m)).mpr (h.trans ((starts (P.begin_early m)).mp le_rfl))

theorem sign_today (hl : P.beginSign n ≤ i) (hu : i < P.beginSign (n+1)) :
    sign P.B i = P.day n :=
  congrArg (first P.B) (le_antisymm (reveal_iff.mpr hu)
    ((starts ((P.begin_early n).trans_le hl)).mp hl))

theorem signed_by (hi : P.B < i) :
    i < assign (epoch P.B i) := (assigned_here ..).trans_le (assign_mono (P.ahead _ hi))

theorem active_day (hi : P.B < i) (ht : i < P.day (n+1)) :
    epoch P.B i ≤ P.day n := (P.day_mono.monotone (index_iff.mpr ht))

theorem before_sign (hi : P.B < i) (ht : i < P.day (n+1)) :
    i < P.beginSign (n+1) := (signed_by hi).trans_le (assign_mono (active_day hi ht))

theorem signs_later (hi : P.B < i) (ht : i < P.day (n+1)) :
    sign P.B i ≤ P.day n := (P.ahead _ hi).trans (active_day hi ht)

end World
end
end Erdos1183
