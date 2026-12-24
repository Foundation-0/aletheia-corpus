/- Reading edition
Assembles elimination statements for subspace systems by joining eliminations on two
disjoint index blocks with a global map defect, by eliminating constant weights, and by
absorbing binomial row factors of injective integer matrices.
-/

module

public import P.Auxiliary.E.EliminationInductiveEntropyBound
import P.Auxiliary.E.EliminationAlongSumDecomposition
import P.Auxiliary.E.EliminationByCoordinateInduction

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace ArithmeticModel
variable {A : ArithmeticModel} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

theorem Elimination2.of_flat_and_projection {S : A.M.Sub (ι ⊕ κ)} {a : ι → ℝ} {a' : κ → ℝ} {c : ι → ℕ} {c' : κ → ℕ}
    {X X' y y'} (h' : A.Elimination2 κ (flat S) a' c' X' y') (h : A.Elimination2 ι (sharp_inequalities_and_all_degrees S) a c X y) :
    ∃ X'', X' + A.globalMapDefect (projLeft ι κ) S + X ≤ X'' ∧
      A.Elimination2 (ι ⊕ κ) S (Sum.elim a a') (Sum.elim c c') X'' (y + y') :=
  Foundations.of_flat_and_projection h' S rfl h
theorem Elimination2.self2 (S : A.M.Sub ι) (α : ℝ) :
    ∃ X, A.Elimination2 ι S (fun _ => α) 0 X (α * FiniteRankModel.size2 S) :=
  Foundations.self2 α _ ι rfl S
theorem Elimination2.binomialRowFactor {g : Matrix κ ι ℤ} (hg : Function.Injective g.mulVec) {S : A.M.Sub ι}
    {S' : A.M.Sub μ} {a : ι → ℝ} {b : κ → ℝ} {a' : μ → ℝ}
    (hab : ∀ k i, g k i ≠ 0 → Real.log |(g k i : ℝ)| ≤ a i - b k) {X y}
    (h : A.Elimination2 (κ ⊕ μ) (blockSum2 (mapIntMatrix g S) S') (Sum.elim b a') 0 X y) :
    ∃ X' y', X + A.globalMapDefect g S ≤ X' ∧ y - logRowSupport g ≤ y' ∧
      A.Elimination2 ((ι ⊕ κ) ⊕ μ) (blockSum2 (blockSum2 S ⊥) S') (Sum.elim (Sum.elim a b) a') 0 X' y' :=
  Foundations.binomialRowFactor hg hab h
end ArithmeticModel
end AuxiliaryTheory
