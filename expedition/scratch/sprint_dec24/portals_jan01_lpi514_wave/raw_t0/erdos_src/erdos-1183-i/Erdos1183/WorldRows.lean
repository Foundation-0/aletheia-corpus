import Erdos1183.WorldJoin
import Erdos1183.WorldJump

/-! Flatten the law of the actual packed table using exactly the
same finite type instance as the sweep. -/
namespace Erdos1183.Near.Schedule.Round
open Finset Law World
open scoped Classical
noncomputable section

variable {ι α τ Ξ Y : Type*} {κ : ℕ → ℕ → Type*}
  [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι]
  [Fintype α] [∀ u l, Fintype (κ u l)] (r : Round α τ κ)

abbrev Label := Σ g : r.table, κ g.val.1 g.val.2

def coins : Bank r.Label :=
  Bank.collect (κ := fun g : r.table => κ g.val.1 g.val.2) (fun g _ => r.raw.rate g.val)

def adjoin (s : Source α Ξ Y ι) : Source r.Space Ξ Y (ι ⊕ r.Label) :=
  augment s r.coins Bank.split

theorem adjoin_law (s : Source α Ξ Y ι) :
    (r.adjoin s).law = r.raw.independent s.law := by
  refine augment_law s r.coins Bank.split (product r.raw.rowLaw) ?_
  intro f
  exact Bank.collect_E (κ := fun g : r.table => κ g.val.1 g.val.2)
    (fun g _ => r.raw.rate g.val) f

end
end Erdos1183.Near.Schedule.Round

namespace Erdos1183
open Finset Filter Growth Growth.Time Growth.Design Word
open Near.Schedule
open scoped Classical
noncomputable section

namespace World
variable {P : World} {S T : Finset ℕ} {i j k l m n t u b d a J : ℕ}
open Near Law
variable {L : Finset ℕ} {ι Y : Type*} {x y : ℕ}
variable {A B D U V : ℕ} {α Ξ : Type*} {R : α → Record}
variable [Fintype Ξ] [Fintype Y] [Fintype ι] [DecidableEq ι]

theorem table_entry (R : α → Record) (L : Finset ℕ) (h : J ≤ u) (ht : u < nextEpoch J)
    (hl : l ≤ group u) : (u,l) ∈ (P.task J S L R).table :=
  List.mem_toFinset.mpr (mem_program.mpr ⟨h,ht.trans_eq (finish_at J).symm,hl⟩)

theorem table_rate (b : P.Batch J S L) (R : α → Record) (h : J ≤ u) (ht : u < nextEpoch J)
    (l : ℕ) : ((P.task J S L R).raw.rate (u,l)).1 = gate (epoch P.B u) u (budget u) l := by
  have hs := (P.ready u (b.tested.trans_le h)).scale J h (2^u)
    (Nat.le_mul_of_pos_left _ (by decide)) (Nat.le_mul_of_pos_left _ (by decide))
  rw [b.at_epoch h ht]
  exact drawRate_eq (R := (P.task J S L R).rates) hs.large h hs.pos.le hs.slow

end World
end
end Erdos1183
