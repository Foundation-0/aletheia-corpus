import Erdos1183.WorldPins
import Erdos1183.WorldPort

/-! The board for one occurrence. Historical masks are read as
conjunctions. Each current entry uses this occurrence's replica. -/
namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {α : Type*} {R : α → Record} {g : Near.Schedule.Slot}
  {z q : P.Item S L}
variable [Fintype α] {ν : Law α} {K : P.KeysAt S g.1 g.2}
variable {ι Y : Type*} [Fintype ι] [DecidableEq ι]
namespace Station
variable (v : Station P J S L R ν g K)
variable {h l₀ m₀ : List (P.Item S L)} {c : Circuit P S L J ι}

abbrev Wire (ι : Type*) (P : World) (J : ℕ) (S L : Finset ℕ) (R : α → Record)
    (g : Near.Schedule.Slot) (n : ℕ) :=
  Full ι (P.KeysAt S) (ports P J S L R) g n

def lane (c : Circuit P S L J ι) (w : Fin n) (hz : v.live z) :
    Board z.val.1.n (Wire ι P J S L R g n) (P.KeysAt S) where
  toForm := v.plan.form z hz
  earlier := Full.seedSet _ _ _ (univ.biUnion fun j : Fin z.val.1.n =>
    c.support z.val.1.i (z.val.1.point j))
  base x j := c.base (Full.seed x) z.val.1.i (z.val.1.point j)
  target _ := Ticket.target z.val
  sign j := .inl (c.gpin z.val.1.i (z.val.1.point j))
  oldHit := c.allowed
  openBits u k := Full.seedSet _ _ _ (c.residual u k)
  pin u l := Full.entry c.trial _ g w (u,l)

def run (v : Station P J S L R ν g K) (C : Y → Circuit P S L J ι) (h : List (P.Item S L)) :
    Render v.plan h Y (Wire ι P J S L R g h.length) where
  board y _ _ ho hj := v.lane (C y) ho.place hj
  shape _ _ _ _ _ := rfl

variable {w : Fin n} {hz : v.live z}

theorem open_eq (x : Wire ι P J S L R g n → Bool) (k : P.KeysAt S u 0) :
    (v.lane c w hz).opening x u k = c.opens (Full.seed x) u k := by
  simp only [Board.opening,lane,Full.seed_pass,Circuit.opens]

theorem initial_reads :
    Reads (κ := fun _ => Bool) (v.lane c w hz).earlier (v.lane c w hz).base := by
  intro x y he
  funext j
  apply c.read _ z.member _ (z.good.covers j)
  intro b hb
  exact he _ (Full.seed_mem.mpr (mem_biUnion.mpr ⟨j,mem_univ _,hb⟩))

theorem unsigned (j : Fin z.val.1.n) :
    (v.lane c w hz).sign j ∉ (v.lane c w hz).earlier := by
  intro hj
  obtain ⟨k,_,h⟩ := mem_biUnion.mp (Full.seed_mem.mp hj)
  exact c.free _ z.member _ (z.good.covers j) _ (z.good.covers k) h

end Station
end World
end
end Erdos1183
