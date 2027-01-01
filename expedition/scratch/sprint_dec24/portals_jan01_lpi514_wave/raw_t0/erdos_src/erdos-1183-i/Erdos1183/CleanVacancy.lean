import Erdos1183.CleanPins

/-!
The old row comparison reduces to literal address collisions. For a
prefix it suffices to check the same positive level at later heights.
For a new main letter, check the sign and the whole later path.
-/
namespace Erdos1183.Near.Schedule.Board
open Finset Law
open scoped Classical
noncomputable section

variable {s : ℕ} {ι : Type*} {κ : ℕ → ℕ → Type*}
  {a : Board s ι κ} {p : Bank ι} {b : ℕ → ℕ}

def CurrentFree (a : Board s ι κ) (old : Finset ι) :=
  ∀ k, a.pin a.t a.h k ∉ old

def PrefixFree (a : Board s ι κ) (old : Finset ι) (l : ℕ) (stale : Sites s) :=
  ∀ u, a.i ≤ u → a.listed u l → ∀ j ∉ stale, a.tag u l j ∉ old

structure MainFree (a : Board s ι κ) (old : Finset ι) (stale : Sites s) : Prop where
  one : Function.Injective a.sign
  small : stale.card ≤ 2
  sign : ∀ j ∉ stale, a.sign j ∉ old
  trials : ∀ l, a.PrefixFree old l stale
  residual : ∀ u, a.i ≤ u → u ≤ a.t → ∀ j ∉ stale, Disjoint old (a.zbits u j)

theorem Wired.current_rate (w : a.Wired p b) (k : κ a.t a.h) :
    (p (a.pin a.t a.h k)).1 = (drawRate a.J a.A (a.t,a.h)).1 := by
  rw [w.rate _ _ a.lower a.present k]
  rcases a.lower.eq_or_lt with he|he
  · rw [← he,w.born,drawRate_eq a.scale.large a.scale.epoch a.scale.pos.le a.scale.slow]
  have hp := (group_pos a.i).trans_le (a.reached he).1
  have hv : gate a.J a.t (a.A a.t) a.h ∈ Set.Icc (0:ℝ) 1 := by
    generalize a.h = l at hp ⊢
    cases l with
    | zero => omega
    | succ l => exact rate_valid (a.scale.large.sixteen.trans a.lower) _ _
  simp only [drawRate,dite_eq_left hv]
  generalize a.h = l at hp ⊢
  cases l with
  | zero => omega
  | succ l => rfl

theorem Wired.positive_rate (w : a.Wired p b) {u l : ℕ}
    (hu : a.i ≤ u) (hl : a.listed u l) (hp : 0 < l) (j : Fin s) :
    (p (a.tag u l j)).1 = Schedule.rate u (group u) l := by
  unfold Board.tag
  rw [w.rate _ _ hu hl]
  cases l with
  | zero => omega
  | succ l => rfl

theorem Wired.equal_tags (w : a.Wired p b) {u v l m : ℕ} {j k : Fin s}
    (hu : a.listed u l) (hv : a.listed v m)
    (he : a.tag u l j = a.tag v m k) :
    u = v ∧ l = m ∧ a.key u l j = a.key u l k := by
  obtain ⟨rfl,rfl⟩ := w.separate _ _ hu _ _ hv _ _ he
  exact ⟨rfl,rfl,w.injective _ _ hu he⟩

end
end Erdos1183.Near.Schedule.Board
