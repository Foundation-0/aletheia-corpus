import HarnessLisp.DataModel

/-! A single effective specializer for arbitrary parameterized partial
    state transformations. No conditions on the size or form of its
    output. It need not be injective or have an inverse. -/
namespace HarnessLisp.DataCriterion
open DataModel DataFlow Unmarked RichTree RichTree.X

def Specializes (R : Run) (supply : X → X) :=
  ∀ F, Program F → ∃ k, ∀ s p x y t, R s (supply (cell k p)) x y t ↔ Action F p s x y t

def Universal (R : Run) := ∃ supply, Total supply ∧ Specializes R supply

def Acceptable (R : Run) := Effective R ∧ Universal R

def Complete (M : System) := ∃ a : DataModel.Format M, Acceptable a.run

theorem erase {R : Run} (h : DataFlow.Complete R) : Acceptable R := by
  obtain ⟨e,f,k⟩ := h
  exact ⟨e,_,f.make,k⟩

end HarnessLisp.DataCriterion
