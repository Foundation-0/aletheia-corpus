import Erdos1183.CleanLidItems
import Erdos1183.CleanYPath
import Erdos1183.CleanYRun
import Erdos1183.WorldPanel

/-!
A physical grid of all distinct initial rows in an epoch. Its
deterministic paths and key footprints are independent of the
incoming record and the laws of the remote product.
-/
namespace Erdos1183.World.Lid
open Finset Law Near Near.Schedule Near.Remote Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S L : Finset ℕ} {J n : ℕ} {G Ω : Type*}

/-- Keep synthesis for dependent alphabets from generalizing a key
subtype to a family varying in the product index. -/
scoped instance alphabetLetter (p : Phase) (S : Finset ℕ) (J : ℕ) {G : Type*}
    (Λ : G → Type*) : ∀ i, Fintype (Remote.Letter (p.Alphabet S J 0) Λ i) :=
  fun i => Remote.instFintypeLetterOfDecidableEq i

structure Setup (P : World) (S L : Finset ℕ) (J n : ℕ) (G : Type*) where
  batch : P.Batch J S L
  ready : Near.Opening.Ready J
  groups : Dyadic G J n

namespace Setup
variable [Fintype G] (v : Setup P S L J n G)

abbrev slab := v.groups.Slab P.phase S
abbrev plane := v.groups.plane P.kit (p := P.phase) rfl v.ready v.batch.fixed.le S
abbrev Draws := Near.Remote.Draws (P.KeysAt S J 0) v.slab
abbrev First (Ω : Type*) := v.plane.Kernel Ω

include v

omit [Fintype G] in
theorem short (x : Sample P S L J) : x.row.val.1.i ≤ 2*J :=
  (v.batch.opened _ x.row.member).le.trans v.batch.short

omit [Fintype G] in
theorem scale (x : Sample P S L J) :
    Scale J x.row.val.1.i x.row.val.1.n (budget x.row.val.1.i) := by
  have h := x.row.scale
  rw [v.batch.birth_eq x.row.member x.fresh] at h
  exact h

def names (x : Sample P S L J) (i : ℕ) :=
  univ.image (fun j : Fin x.row.val.1.n => P.phase.main i (x.row.val.1.point j))

omit [Fintype G] in
theorem signs (x y : Sample P S L J) :
    (names y x.row.val.1.i).card ≤ rowRoom x.row.val.1.i := by
  refine card_image_le.trans ?_
  rw [card_univ,Fintype.card_fin]
  have ht := v.short y
  have hx := x.fresh
  unfold rowRoom
  exact (length_bits y.row.sizes.2).mono (by
    have hp : (x.row.val.1.i+1)^2 ≤ (x.row.val.1.i+1)^4 :=
      Nat.pow_le_pow_right (by positivity) (by decide)
    nlinarith only [hp,ht,hx,x.row.good.ipos])

def path (R : Ω → Record) (x : Sample P S L J) :
    v.plane.Row Ω (Set ℕ) :=
  x.row.good.path.opening v.groups P.kit rfl v.ready v.batch.fixed.le
    (v.short x) (v.scale x)
    (fun w j => (R w).incoming P x.row.val.1.i (x.row.val.1.point j))
    (fun _ => Ticket.target x.row.val)

variable [DecidableEq G]

abbrev grid (r : v.First Ω) (R : Ω → Record) :=
  r.grid (v.path R) names

end Setup
end
end Erdos1183.World.Lid
