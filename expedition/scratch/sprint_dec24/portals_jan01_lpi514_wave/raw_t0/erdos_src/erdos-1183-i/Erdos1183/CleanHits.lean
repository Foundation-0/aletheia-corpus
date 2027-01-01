import Erdos1183.CleanBoardRepeated

/-!
Price classification uses only symbolic repeated letters and the
positions exposed by older rows. Choices are independent of all
Bernoulli outcomes, old or new.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

structure Hits (s : ℕ) where
  repeated : Prop
  main : Sites s
  atLevel : ℕ → Sites s

variable {s : ℕ} {ι γ : Type*} {κ : ℕ → ℕ → Type*}

namespace Hits
variable (H : Hits s) (a : Form s κ)

def fresh := ¬H.repeated ∧ H.main.card ≤ 2

def few (l : ℕ) := (H.atLevel l).card ≤ 4

def price :=
  if H.fresh then
    if a.actual then Price.fresh (a.A a.i) s else .short (a.A a.i) a.i s
  else if a.i = a.t then .now (a.A a.i) a.i a.t
  else if H.few (group a.i) then .original (a.A a.i) a.i
  else if group a.i < a.h ∧ H.few a.h then .raised (a.A a.i) a.i (a.t-a.i)
  else .now (a.A a.i) a.i a.t

def sites [DecidableEq γ] (key : Fin s → γ) : Finset γ :=
  if H.fresh ∧ a.actual then (univ \ H.main).image key else ∅

theorem restored : (H.price a).base ≤ (H.price a).upper := by
  unfold price
  split
  · split
    · simp only [Price.base,Price.upper,Event.basePrice]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [a.scale.pos]))
        (by positivity)
    · exact le_rfl
  split_ifs <;> exact le_rfl

theorem main_repeat (h : ¬H.fresh) : H.repeated ∨ 3 ≤ H.main.card := by
  by_cases he : H.repeated
  · exact Or.inl he
  exact Or.inr (by have : ¬ H.main.card ≤ 2 := fun hs => h ⟨he,hs⟩; omega)

theorem fine (hi : a.i < a.t) (hr : ¬ H.few (group a.i))
    (hn : ¬(group a.i < a.h ∧ H.few a.h)) :
    5 ≤ (H.atLevel a.h).card := by
  have he : ¬ H.few a.h := by
    intro h
    rcases (a.reached hi).1.eq_or_lt with h'|h'
    · exact hr (h' ▸ h)
    exact hn ⟨h',h⟩
  exact Nat.lt_of_not_ge he

end Hits

namespace Board

structure Compatible (a : Board s ι κ) (old : Finset ι) (H : Hits s) : Prop where
  current : a.CurrentFree old
  main : H.fresh → a.MainFree old H.main
  level : ∀ l, group a.i ≤ l → l ≤ a.h → a.PrefixFree old l (H.atLevel l)

end Board
end
end Erdos1183.Near.Schedule
