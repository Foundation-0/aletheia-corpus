import Erdos1183.CleanLidSetup

/-!
Add the new supermask to the record. Its only active sites are
inside the current footprint. No earlier trial can read the
newly written entry.
-/
namespace Erdos1183.World.Lid.Setup
open Finset Law Near Near.Schedule Growth Growth.Time
open scoped Classical
noncomputable section

variable {P : World} {S L : Finset ℕ} {J n i t x : ℕ} {G Ω : Type*}
    [Fintype G] (v : Setup P S L J n G) (r : Record) (y : v.Draws)

def write : Record :=
  {r with super := fun t x => if t = J then
      if hx : x ∈ S then decide (y ∈ v.plane.takes (P.phase.key S J 0 ⟨x,hx⟩))
      else r.super t x
    else r.super t x}

def next (R : Ω → Record) (z : Ω × v.Draws) := v.write (R z.1) z.2

theorem old (ht : t ≠ J) : (v.write r y).super t x = r.super t x := by
  simp only [write,ite_eq_right ht]

theorem at_site (hx : x ∈ S) :
    (v.write r y).super J x = true ↔ y ∈ v.plane.takes (P.phase.key S J 0 ⟨x,hx⟩) := by
  simp only [write,ite_true,dite_eq_left hx,decide_eq_true_eq]

theorem test (hx : x ∈ S) (h : (v.write r y).super J x = true) (j : Option G) :
    v.plane.test (P.phase.key S J 0 ⟨x,hx⟩) j y = true :=
  (v.at_site r y hx).mp h j

theorem legal (hr : r.Legal P S) : (v.write r y).Legal P S := by
  refine ⟨hr.initial,hr.signs,?_,hr.trials⟩
  intro t x hx u hu he
  by_cases ht : t = J
  · subst t
    have hk : P.phase.key S J 0 ⟨x,hx⟩ = P.phase.key S J 0 ⟨u,hu⟩ := Subtype.ext he
    simp only [write,ite_true,dite_eq_left hx,dite_eq_left hu,hk]
  rw [v.old _ _ ht,v.old _ _ ht,hr.super _ _ hx _ hu he]

theorem prefix_mask (ht : epoch P.B t < J) (k : ℕ) :
    (v.write r y).mask P t x k = r.mask P t x k := by
  induction k with
  | zero => rw [Record.mask,Record.mask,v.old _ _ ht.ne]; rfl
  | succ k ih => rw [Record.mask,Record.mask,ih]; rfl

theorem incoming (hi : epoch P.B i ≤ J) (x : ℕ) :
    (v.write r y).incoming P i x = r.incoming P i x := by
  refine congrArg₂ Bool.xor rfl (blend_congr ?_)
  intro j hj
  obtain ⟨hj₁,hj₂⟩ := mem_Ico.mp hj
  exact v.prefix_mask r y ((epoch_le hj₁).trans_lt (hj₂.trans_le hi)) _

theorem screen (q : Sample P S L J) (R : Ω → Record) :
    P.screen (v.write r y) q.row.val.1.x q.row.val.1.d q.row.val.1.n q.row.val.1.i =
      (v.path R q).mask y := by
  ext j
  rw [World.screen,v.batch.birth_eq q.row.member q.fresh,mem_filter,
    and_iff_right (mem_univ _)]
  exact (v.at_site r y (q.row.good.covers j)).trans ((v.path R q).hit y j).symm

end
end Erdos1183.World.Lid.Setup
