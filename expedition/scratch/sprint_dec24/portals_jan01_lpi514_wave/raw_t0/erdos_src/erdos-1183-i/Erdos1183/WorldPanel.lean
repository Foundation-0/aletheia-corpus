import Erdos1183.WorldBatch
import Erdos1183.WorldGate

/-! Realization of the ordinary tracks on one assignment slab.
All sites in a column use the same choice of representative. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
variable {L : Finset ℕ} {α : Type*}

def pickKey {P : World} {S : Finset ℕ} {u l : ℕ} (k : P.KeysAt S u l) :=
  (mem_image.mp k.property).choose

theorem pick_spec (k : P.KeysAt S u l) :
    pickKey k ∈ S ∧ P.phase.name u l (pickKey k) = k.val :=
  (mem_image.mp k.property).choose_spec

def lid (P : World) (S : Finset ℕ) (r : Record) (u : ℕ) (k : P.KeysAt S u 0) :=
  r.super (epoch P.B u) (pickKey k)

def frozen (P : World) (S : Finset ℕ) (J i : ℕ) (r : Record) : Deck (P.KeysAt S) :=
  fun u h k => (if i < J ∧ h = 0 then r.super (epoch P.B u) (pickKey k) else true) &&
    r.trial u h (pickKey k)

def screen (P : World) (r : Record) (x d n i : ℕ) : Near.Sites n :=
  univ.filter fun j => r.super (epoch P.B i) (x+j.val*d)

def panel (z : P.Item S L) (R : α → Record) :
    Panel α (P.KeysAt S) z.val.1.n where
  start a j := (R a).incoming P z.val.1.i (z.val.1.point j)
  target := Ticket.target z.val
  gate a := P.screen (R a) z.val.1.x z.val.1.d z.val.1.n z.val.1.i
  key := z.good.path.key

def task (P : World) (J : ℕ) (S L : Finset ℕ) (R : α → Record) :
    Round α (P.Item S L) (P.KeysAt S) where
  start := J
  count := delay J
  rates i := budget i
  row z := (panel z R).track (epoch P.B z.val.1.i) z.val.1.i
    (fun a => P.frozen S J z.val.1.i (R a)) (fun a => P.lid S (R a))
  cost g := Levy.charge g.1
  fee g _ := Levy.prune g.1

namespace Batch
variable (h : P.Batch J S L) (R : α → Record)
include h

theorem fit : (P.task J S L R).fit := by
  intro z
  refine ⟨z.scale,h.birth_eq z.member,?_,?_⟩
  · change z.val.1.i < J + delay J
    rw [finish_at]
    exact h.opened _ z.member
  change J + delay J ≤ z.val.1.i^2+1
  rw [finish_at]
  exact h.near _ z.member

theorem applied : Levy.Applied (P.task J S L R) := by
  refine ⟨?_,fun _ hu _ => (h.late _ (h.tested.trans_le hu)).1,fun _ => rfl,fun _ _ => rfl⟩
  exact (finish_at J).le.trans h.short

theorem limits [Fintype α] : (P.task J S L R).limits :=
  (h.applied R).limits P.kit rfl h.region ((Nat.zero_lt_of_lt h.tested).trans_le h.room)
    le_rfl (fun _ hu hv => h.exacted_le hu (hv.trans_eq (finish_at J))) (h.fit R)
end Batch
end World
end
end Erdos1183
