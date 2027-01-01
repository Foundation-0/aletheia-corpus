import Erdos1183.WorldPanel

/-! Apply the newly sampled ordinary table at its legal physical
positions. No other column is changed. -/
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

def ink (P : World) (J : ℕ) (S L : Finset ℕ) (R : α → Record)
    (w : (P.task J S L R).Space) : Record :=
  { R w.1 with trial := fun u l x =>
      if (u,l) ∈ (P.task J S L R).table then
        if hx : x ∈ S then unwrap w.2 u l (P.phase.key S u l ⟨x,hx⟩) else false
      else (R w.1).trial u l x }

theorem ink_legal (hw : (R w.1).Legal P S) : (P.ink J S L R w).Legal P S := by
  refine ⟨hw.initial,hw.signs,hw.super,?_⟩
  intro u l x hx y hy he
  unfold ink
  simp only [dite_eq_left hx,dite_eq_left hy]
  split
  · exact congrArg _ (Phase.key_eq.mpr he)
  exact hw.trials _ _ _ hx _ hy he

theorem ink_before {x : ℕ} (hu : u < J) :
    (P.ink J S L R w).trial u l x = (R w.1).trial u l x := by
  have hm : (u,l) ∉ (P.task J S L R).table :=
    fun h => (not_le_of_gt hu) (mem_program.mp (List.mem_toFinset.mp h)).1
  exact ite_eq_right hm

theorem ink_mask {x : ℕ} (hu : u < J) :
    (P.ink J S L R w).mask P u x l = (R w.1).mask P u x l := by
  induction l with
  | zero => rw [Record.mask,Record.mask,ink_before hu];rfl
  | succ l ih => rw [Record.mask,Record.mask,ih,ink_before hu]

theorem ink_input (b : P.Batch J S L) (z : P.Item S L) (x : ℕ) :
    (P.ink J S L R w).incoming P z.val.1.i x = (R w.1).incoming P z.val.1.i x := by
  have hl : epoch P.B z.val.1.i ≤ J := by
    rcases le_total J z.val.1.i with he|he
    · exact (b.birth_eq z.member he).le
    exact (epoch_le z.good.active).trans he
  exact congrArg₂ Bool.xor rfl (blend_congr fun u hu =>
    ink_mask ((mem_Ico.mp hu).2.trans_le hl))

theorem ink_new (hm : (u,l) ∈ (P.task J S L R).table) (x : S) :
    (P.ink J S L R w).trial u l x.val = unwrap w.2 u l (P.phase.key S u l x) := by
  simp only [ink,ite_eq_left hm,dite_eq_left x.property]

end World
end
end Erdos1183
