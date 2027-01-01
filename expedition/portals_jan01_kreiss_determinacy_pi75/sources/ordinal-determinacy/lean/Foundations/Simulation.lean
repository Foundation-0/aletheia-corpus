import Foundations.Magidor
import UniversalDet.DefBinder

/-! A finite first-order test for elementarity between set domains.
A graph records paired truth tables for five operations on assignments.
The ambient structure need only contain finite assignments. -/
namespace UniversalDet.Foundations.Simulation
noncomputable section
open ZFSet OrdinalDefinition

def Step (F : Operation) (W w G X Y : Z) : Prop :=
  ∀ n ∈ w, ∀ B ∈ W, ∀ b ∈ W, ∀ C ∈ W, ∀ c ∈ W,
    pair B b ∈ G → pair C c ∈ G →
      ∃ A ∈ W, ∃ a ∈ W, pair A a ∈ G ∧ F W n X B C A ∧ F W n Y b c a

def Relates (W w G X Y : Z) : Prop :=
  (∀ x ∈ X, ∃ y ∈ Y, pair x y ∈ G) ∧
  (∀ x ∈ X, ∀ y ∈ Y, ∀ z ∈ Y, pair x y ∈ G → pair x z ∈ G → y = z) ∧
  (∀ i ∈ w, pair i i ∈ G) ∧
  (∀ p ∈ W, ∀ q ∈ W, ∀ A ∈ W, ∀ a ∈ W,
    pair p q ∈ G → pair A a ∈ G → (p ∈ A ↔ q ∈ a)) ∧
  (∀ n ∈ w, ∀ p ∈ W, IsFunc n X p → ∃ q ∈ W, pair p q ∈ G ∧ IsFunc n Y q ∧
    ∀ i ∈ n, ∀ x ∈ X, ∀ y ∈ Y, pair i x ∈ p → pair x y ∈ G → pair i y ∈ q)

def Test (W w G X Y : Z) : Prop :=
  Relates W w G X Y ∧ Step eqOp W w G X Y ∧ Step memOp W w G X Y ∧
    Step negOp W w G X Y ∧ Step bothOp W w G X Y ∧ Step someOp W w G X Y

theorem step_code {ι : Type} {F : Operation} (code : Code F) (w G X Y : ι) :
    Expressible (fun W v => Step F W (v w) (v G) (v X) (v Y)) := by
  unfold Step
  apply Expressible.boundedAll
  iterate 4 apply Expressible.univ
  apply Expressible.impl
  · firstOrder
  apply Expressible.impl
  · firstOrder
  iterate 2 apply Expressible.bound
  apply Expressible.conj
  · firstOrder
  apply Expressible.conj <;> apply code

theorem test_code {ι : Type} (w G X Y : ι) :
    Expressible (fun W v => Test W (v w) (v G) (v X) (v Y)) := by
  unfold Test
  refine Expressible.conj ?_ ((step_code code_eq w G X Y).conj
    ((step_code code_mem w G X Y).conj ((step_code code_neg w G X Y).conj
      ((step_code code_both w G X Y).conj (step_code code_some w G X Y)))))
  unfold Relates
  firstOrder

end
end UniversalDet.Foundations.Simulation
