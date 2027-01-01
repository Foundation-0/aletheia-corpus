import Erdos1183.WorldColumn
import Erdos1183.WorldHeld

/-! Flatten the zero level on the current round without changing
any actual earlier discrepancy or guard. -/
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

variable {w : (P.task J S L R).Space} {r s : Record}

abbrev localRow (R : α → Record) (J : ℕ) (z : P.Item S L)
    (w : (P.task J S L R).Space) :=
  localEpoch (((P.task J S L R).row z).seen J w)

theorem grid_entry (hr : (R w.1).Legal P S) (z : P.Item S L) (j : Fin z.val.1.n) :
    (localRow R J z w).table u l j =
      ((if z.val.1.i < J ∧ l = 0 then (R w.1).super (epoch P.B u) (z.val.1.point j)
        else true) && (P.ink J S L R w).trial u l (z.val.1.point j)) :=
  ink_column hr z (z.good.path.site j)

theorem grid_z (z : P.Item S L) (j : Fin z.val.1.n) :
    j ∈ (localRow R J z w).Z ↔ z.val.1.i < J ∨
      (R w.1).super (epoch P.B z.val.1.i) (z.val.1.point j) = true := by
  change j ∈ (if z.val.1.i < J then univ else
    P.screen (R w.1) z.val.1.x z.val.1.d z.val.1.n z.val.1.i) ↔ _
  by_cases hi : z.val.1.i < J <;> simp [hi,screen,Ray.point]
  exact mem_univ j

theorem flatten (v : P.Batch J S L) (hr : (R w.1).Legal P S) (z : P.Item S L) :
    ((P.ink J S L R w).flat P z.val.1).Imports (localRow R J z w)
      (epoch P.B z.val.1.i) (nextEpoch J) := by
  refine ⟨?_,rfl,?_,?_⟩
  · funext j
    exact (ink_input (w := w) v z (z.val.1.point j)).symm
  · intro u hu ht j
    change ((P.ink J S L R w).gates P u 0 (z.val.1.point j) = true) ↔
      j ∈ (localRow R J z w).Z ∧ (localRow R J z w).table u 0 j = true
    rw [grid_z,grid_entry hr]
    by_cases hi : z.val.1.i < J
    · simp [Record.gates,hi,ink]
    have hb := v.birth_eq z.member (le_of_not_gt hi)
    have he := v.at_epoch (hb.ge.trans hu) ht
    simp [Record.gates,hi,he,hb,ink]
  intro u _ _ l hl _ j
  change (P.ink J S L R w).gates P u l (z.val.1.point j) = (localRow R J z w).table u l j
  rw [grid_entry hr]
  simp [Record.gates,hl.ne']

theorem ink_holds (v : P.Batch J S L) (hr : (R w.1).Legal P S) (z : P.Item S L)
    (hh : ((P.task J S L R).row z).held J (fun i => budget i) (nextEpoch J) w) :
    (P.ink J S L R w).Holds P z.val (nextEpoch J) :=
  (flatten v hr z).held z.scale
    ((localEpoch_renamed (((P.task J S L R).row z).seen J w)).held hh)

end World
end
end Erdos1183
