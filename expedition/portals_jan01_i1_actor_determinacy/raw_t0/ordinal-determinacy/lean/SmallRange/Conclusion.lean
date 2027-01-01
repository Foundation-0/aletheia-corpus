import SmallRange.Reflect

namespace VerificationMaster.SmallRange.Prefix
noncomputable section
open ZFSet UniversalDet Search.Code Search.Code.Small Measure TA Boundary Foundations
open Classical Forcing Iteration
variable {D H A B P R T I U X Y W N E F p q r s t k n u g z y x : Z} {ι : Type}
set_option maxHeartbeats 1500000

/- For a fixed formula the conclusion about the separated subset is first-order over D. -/

open Construct

def Conclusion (M z A X : Z) (φ : Form (Option ι)) (v : ι → Z) :=
  ∃ Y ∈ M, RelL M z A Y ∧ (∀ a ∈ Y, a ∈ X) ∧
    ∀ y ∈ X, y ∈ Y ↔ Holds M φ (bindVar y v)

theorem conclusion_iff {φ : Form (Option ι)} {v : ι → Z} :
    Conclusion D ∅ A X φ v ↔ X.sep (fun y => Holds D φ (bindVar y v)) ∈ L D A := by
  constructor
  · rintro ⟨Y,a,b,c,d⟩
    have h : Y = X.sep (fun y => Holds D φ (bindVar y v)) := by
      ext y
      rw [mem_sep]
      exact ⟨fun t => ⟨c y t,(d y (c y t)).mp t⟩,fun t => (d y t.1).mpr t.2⟩
    rw [←h]
    exact mem_sep.mpr ⟨a,b⟩
  intro h
  exact ⟨_,(mem_sep.mp h).1,(mem_sep.mp h).2,fun _ t => (mem_sep.mp t).1,
    fun _ i => ⟨fun t => (mem_sep.mp t).2,fun t => mem_sep.mpr ⟨i,t⟩⟩⟩

theorem conclusion_code {β : Type} (φ : Form (Option ι)) (z a x : β) (g : ι → β) :
    Expressible (fun M v => Conclusion M (v z) (v a) (v x) φ (v ∘ g)) := by
  unfold Conclusion
  apply Expressible.bound
  apply Expressible.conj (rel_code _ _ _)
  apply Expressible.conj
  · firstOrder
  apply Expressible.boundedAll
  apply Expressible.iff (Expressible.member _ _)
  refine Block.change (pure_expr φ (Option.map (some ∘ g))) ?_
  intro M v
  rw [show v ∘ Option.map (some ∘ g) = bindVar (v none) (v ∘ some ∘ some ∘ g)
    from funext fun i => by cases i <;> rfl]
  rfl

theorem ascend [Fintype ι] {π : Z → Z} (w : ModelsZF W) (e : Limit.Map W D π)
    (a : A ∈ W) (xw : X ∈ W) (φ : Form (Option ι)) {v : ι → Z} (u : InModel W v)
    (l : X.sep (fun y => Holds W φ (bindVar y v)) ∈ L W A) :
    (π X).sep (fun y => Holds D φ (bindVar y (π ∘ v))) ∈ L D (π A) := by
  have r : Conclusion W ∅ A X φ v ↔ Conclusion D (π ∅) (π A) (π X) φ (π ∘ v) :=
    transfer (conclusion_code φ none (some none) (some (some none)) (some ∘ some ∘ some))
      e.elem e.left e.right (bindVar ∅ (bindVar A (bindVar X v)))
        (((u.cons xw).cons a).cons w.empty)
  rw [empty_map w e] at r
  exact conclusion_iff.mp (r.mp (conclusion_iff.mpr l))

end
end VerificationMaster.SmallRange.Prefix
