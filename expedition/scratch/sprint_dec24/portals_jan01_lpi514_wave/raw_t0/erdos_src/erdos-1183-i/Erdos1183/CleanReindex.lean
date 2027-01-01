import Erdos1183.CleanImport

/-!
Lift a scheduled row to a larger legal alphabet before flattening its
W trial for the next epoch. Only the ordinary entries at actual keys
of the row matter. This includes zeros of unsampled off-list entries.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

variable {J i s t : ℕ} {κ κ' : ℕ → ℕ → Type*} {R : ℝ} {z : Word s}

theorem same_origin {o p : Origin s} (hl : o.last = p.last) (hz : o.Z = p.Z)
    (hm : o.masks = p.masks) (he : o.early = p.early) (hw : o.word = p.word)
    (hq : o.quota = p.quota) (hh : o.large = p.large) : o = p := by
  cases o
  cases p
  simp_all only

namespace Epoch

structure Renamed (p : Epoch s κ) (q : Epoch s κ') : Prop where
  word : p.word = q.word
  Z : p.Z = q.Z
  entries : ∀ u l j, p.table u l (p.key u l j) = q.table u l (q.key u l j)

namespace Renamed

variable {p : Epoch s κ} {q : Epoch s κ'} (a : p.Renamed q)
include a

theorem masks (u : ℕ) : p.masks u = q.masks u := by
  have he (l : ℕ) : draw (p.key u l) (p.table u l) = draw (q.key u l) (q.table u l) := by
    ext j
    simp [draw,a.entries]
  simp only [Epoch.masks,a.Z,he]

theorem output (u n : ℕ) : p.output u n = q.output u n := by
  have he : ∀ w, p.applyEdits u w n = q.applyEdits u w n := by
    induction n generalizing u with
    | zero => intro w; rfl
    | succ n ih => intro w; rw [applyEdits,applyEdits,edit,edit,a.masks,ih]
  exact (he _).trans (congrArg (fun w => q.applyEdits u w n) a.word)

theorem origins (J i : ℕ) (R : ℝ) : p.origin J i R = q.origin J i R :=
  same_origin rfl a.Z (a.masks _) a.word (a.output _ _) rfl rfl

theorem span (i u n : ℕ) (R : ℝ) : p.span i R u n = q.span i R u n := by
  induction n generalizing u with
  | zero => rfl
  | succ n ih =>
    have hs : p.step i R u = q.step i R u := by rw [step,step,a.masks]
    rw [Epoch.span,Epoch.span,hs,ih]

theorem held (h : p.Held J i R z t) : q.Held J i R z t := by
  refine ⟨h.later,by rw [← a.origins]; exact h.guards,?_⟩
  rw [incoming,← a.origins,← a.span]
  exact h.good

end Renamed
end Epoch
end
end Erdos1183.Near.Schedule
