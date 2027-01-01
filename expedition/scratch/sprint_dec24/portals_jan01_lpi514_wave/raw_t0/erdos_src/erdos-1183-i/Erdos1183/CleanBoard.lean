import Erdos1183.CleanPrefixFailure
import Erdos1183.CleanGrant

/-!
A literal row in a fixed expanded list. Each ordinary draw has one
address per table key. Each supermask decision has a fixed old result
and a finite set of residual bits. At a later gate every supermask is
absorbed into its own W trial. All unnamed table entries are ignored.
-/
namespace Erdos1183.Near.Schedule
open Finset Law
open scoped Classical
noncomputable section

structure Form (s : ℕ) (κ : ℕ → ℕ → Type*) where
  J : ℕ
  i : ℕ
  t : ℕ
  h : ℕ
  A : ℕ → ℝ
  scale : Scale J i s (A i)
  lower : i ≤ t
  upper : t ≤ i^2
  slot : h ≤ group t
  reached : i < t → group i ≤ h ∧ h ≤ group i+1
  key : ∀ u l, Fin s → κ u l

structure Board (s : ℕ) (ι : Type*) (κ : ℕ → ℕ → Type*) extends Form s κ where
  earlier : Finset ι
  base : (ι → Bool) → Word s
  target : (ι → Bool) → Word s
  sign : Fin s → ι
  oldHit : ∀ u, κ u 0 → Prop
  openBits : ∀ u, κ u 0 → Finset ι
  pin : ∀ u l, κ u l → ι

variable {s : ℕ} {ι : Type*} {κ : ℕ → ℕ → Type*}

namespace Form

variable (a : Form s κ)

def depth := max a.h (group a.i)

def listed (u l : ℕ) :=
  a.J ≤ u ∧ u ≤ a.t ∧ l ≤ group u ∧ l ≤ a.depth ∧ (u = a.t → l ≤ a.h)

def actual := a.i < a.t ∨ a.h = group a.i

theorem start : a.J ≤ a.t := a.scale.epoch.trans a.lower

theorem present : a.listed a.t a.h :=
  ⟨a.start,le_rfl,a.slot,le_max_left _ _,fun _ => le_rfl⟩

theorem initial (l : ℕ) (hl : l ≤ a.h) (he : a.i = a.t) : a.listed a.i l := by
  rw [he]
  exact ⟨a.start,le_rfl,hl.trans a.slot,hl.trans (le_max_left _ _),fun _ => hl⟩

theorem active (ha : a.actual) : group a.i ≤ a.h := by
  rcases ha with h|h
  · exact (a.reached h).1
  exact h.ge

theorem path {u l : ℕ} (hu : a.i ≤ u) (hv : u ≤ a.t)
    (hl : l ≤ group u) (hk : l ≤ a.h) : a.listed u l :=
  ⟨a.scale.epoch.trans hu,hv,hl,hk.trans (le_max_left _ _),fun _ => hk⟩

end Form

namespace Board
variable (a : Board s ι κ)

def tag (u l : ℕ) (j : Fin s) := a.pin u l (a.key u l j)
def zbits (u : ℕ) (j : Fin s) := a.openBits u (a.key u 0 j)
def allowed (u : ℕ) (j : Fin s) := a.oldHit u (a.key u 0 j)

def opening (x : ι → Bool) (u : ℕ) (k : κ u 0) : Bool :=
  decide (a.oldHit u k ∧ x ∈ passes (a.openBits u k))

def cover (x : ι → Bool) : Sites s :=
  if a.i = a.t then draw (a.key a.i 0) (a.opening x a.i) else univ

def column (x : ι → Bool) (u : ℕ) : ∀ l, κ u l → Bool
  | 0 => fun k => if a.listed u 0 then
      (if a.i = a.t then x (a.pin u 0 k) else a.opening x u k && x (a.pin u 0 k))
      else false
  | l+1 => fun k => if a.listed u (l+1) then x (a.pin u (l+1) k) else false

def sample (x : ι → Bool) : Epoch s κ :=
  ⟨flip (a.base x) (draw a.sign x), a.cover x, a.key, a.column x⟩

def bad := {x | (a.sample x).Failed a.J a.i (a.A a.i) (a.target x) a.t a.h ∧
  (a.i < a.t → ((a.sample x).origin a.J a.i (a.A a.i)).guarded
    (a.target x) (group a.i+1))}

def event : Event s ι κ where
  J := a.J
  i := a.i
  t := a.t
  h := a.h
  A := a.A
  scale := a.scale
  lower := a.lower
  upper := a.upper
  slot := a.slot
  sample := a.sample
  target := a.target
  bad := a.bad
  failed _ h := h.1

def scope [Fintype ι] : Finset ι := univ.filter fun k =>
  k ∈ a.earlier ∨ (∃ j, a.sign j = k) ∨
  (∃ u, a.J ≤ u ∧ u ≤ a.t ∧ ∃ j, k ∈ a.zbits u j) ∨
  (∃ u l, a.listed u l ∧ ∃ j, a.tag u l j = k)

end Board
end
end Erdos1183.Near.Schedule
