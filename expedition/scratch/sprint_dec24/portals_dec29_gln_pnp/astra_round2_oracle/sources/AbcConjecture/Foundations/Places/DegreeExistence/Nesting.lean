module

public import AbcConjecture.Foundations.Places.DegreeExistence.Runs
import AbcConjecture.Foundations.Places.DegreeExistence.Nesting.NestingRule
import AbcConjecture.Foundations.Places.DegreeExistence.Nesting.GatingRule

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace Arith
variable {A : Arith} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem Closes.nest {S : A.M.Sub (ι ⊕ κ)} {a : ι → ℝ} {a' : κ → ℝ} {c : ι → ℕ} {c' : κ → ℕ} {X X' y y'}
    (h' : A.Closes κ (flat S) a' c' X' y') (h : A.Closes ι (sharp S) a c X y) :
    ∃ X'', X' + A.eTotalTorsion (fstProjMatrix ι κ) S + X ≤ X'' ∧
      A.Closes (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') := Nest.nest h' S rfl h

theorem Closes.closes_by_unit_columns (S : A.M.Sub ι) (α : ℝ) : ∃ X, A.Closes ι S (fun _ => α) 0 X (α * FiniteLengthSystem.lg S) :=
  Nest.closes_by_unit_columns_of_card α _ ι rfl S

theorem Closes.gate {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι} {S' : A.M.Sub μ}
    {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ} (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.Closes (κ ⊕ μ) (subDirectSum (img g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.eTotalTorsion g S ≤ X' ∧ y - sumLogRowSupport g ≤ y' ∧
      A.Closes ((ι ⊕ κ) ⊕ μ) (subDirectSum (subDirectSum S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' := Nest.gate hg hab h

end Arith
end AbcFoundations
