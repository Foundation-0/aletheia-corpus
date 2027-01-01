import Erdos1183.CleanBoardCurrent

/-!
Both repeated-row survival certificates use the same suffix of
private trials. Their initial word and the mask immediately before
the initiating trial are visible after that suffix is removed.
-/
namespace Erdos1183.Near.Schedule.Board
open Finset Law
open scoped Classical
noncomputable section

variable {s d u : ℕ} {ι : Type*} {κ : ℕ → ℕ → Type*}
  {a : Board s ι κ} {p : Bank ι} {b : ℕ → ℕ} {old : Finset ι} {S : Sites s}

theorem activation_word (a : Board s ι κ) (d : ℕ) (x : ι → Bool) :
    (a.event.previous d x).word = (a.sample x).output a.J (a.event.height d-a.J) := by
  have hj := a.scale.epoch
  have he : a.event.height d = a.i+(d+1) := rfl
  rw [show a.event.height d-a.J = a.i-a.J+1+d by omega]
  exact (a.sample x).actual hj d

theorem original_support (a : Board s ι κ) (x : ι → Bool) :
    (a.event.original x).mask (a.event.original x).last =
      ((a.sample x).masks a.i).through (group a.i-1) := by
  change (a.event.original x).mask (group a.i) = _
  have hh := group_pos a.i
  generalize group a.i = k at hh ⊢
  cases k with
  | zero => omega
  | succ k => rfl

namespace Wired
variable [Fintype ι] [DecidableEq ι] (w : a.Wired p b)
include w

def original_term (hi : a.i < a.t) (hs : S.card ≤ 4)
    (hf : a.PrefixFree old (group a.i) S) : a.event.Original p old :=
  let h : a.Begins a.i := ⟨le_rfl,a.lower,(a.reached hi).1⟩
  { actual := Or.inl hi
    guards := fun _ hx => hx.2 hi
    trail := w.trail h hs
    ext := a.exterior (suffix a.i)
    prev := w.avoids h hs hf
    outside := w.outside h hs
    word := w.ext_before a.scale.epoch (fun _ hv _ he => (not_le_of_gt hv) he.1)
    target := w.ext_target _
    mask := by
      intro x y he
      dsimp only
      rw [a.original_support,a.original_support]
      exact w.ext_mask (D := suffix a.i) (u := a.i) (l := group a.i-1) (fun _ hk ht => by have := ht.2; have := group_pos a.i; omega) x y he }

def at_rise (hd : d < a.event.age) (hs : S.card ≤ 4)
    (hr : group (a.event.height d) = a.h)
    (hh : group a.i < a.h) (hf : a.PrefixFree old a.h S) :
    a.event.AtRise d p old :=
  let u := a.event.height d
  let h : a.Begins u := ⟨a.event.height_ge d,a.event.height_le hd,hr.le⟩
  { trail := w.trail h hs
    ext := a.exterior (suffix u)
    prev := w.avoids h hs (by rw [show group u = a.h from hr]; exact hf)
    outside := w.outside h hs
    word := by
      intro x y he
      dsimp only
      rw [a.activation_word,a.activation_word]
      exact w.ext_before (a.scale.epoch.trans h.after)
        (fun _ hv _ he => (not_le_of_gt hv) he.1) x y he
    target := w.ext_target _
    mask := w.ext_mask (fun _ hk he => (not_le_of_gt hh)
      (hr.symm.le.trans (he.2.le.trans hk))) }

theorem promoted (hi : a.i < a.t) (hs : S.card ≤ 4)
    (hh : group a.i < a.h) (hf : a.PrefixFree old a.h S) :
    a.event.Promotion p old := by
  refine ⟨Or.inl hi,hh,?_⟩
  intro d hd hn
  obtain ⟨x,hx⟩ := hn
  have he : group (a.event.height d) = a.h := by
    rw [(a.event.activation_live hx).2]
    exact le_antisymm hh (a.reached hi).2
  exact ⟨w.at_rise hd hs he hh hf⟩

end Wired
end
end Erdos1183.Near.Schedule.Board
