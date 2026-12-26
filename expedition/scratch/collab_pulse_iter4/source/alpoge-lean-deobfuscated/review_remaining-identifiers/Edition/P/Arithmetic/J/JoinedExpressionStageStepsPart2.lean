/- Reading edition
Characterizes submodule membership for joined expressions, compares two grid-expression
versions, and proves the monomial lifting, Frobenius power and derivative expansion steps
of the stage argument.
-/

import P.Arithmetic.I.InertiaArgumentStepStatementsPart2
import P.Arithmetic.W.WittSubstitutionAndExpansionMembershipPart2

noncomputable section
namespace ArithmeticCore.ConstantTuple2.CoordinateVanishing
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial
open AuxiliaryTheory.CoordinateModels (LatticeExpression)

theorem mem_joinExpressions_iff {ι V : Type} [Fintype ι] [DecidableEq ι] {p : ℕ} [Fact p.Prime] {dep : ι → ℕ} {N : ℝ}
    {y : V → ι → ℤ} {q : truncatedSpace p dep (PrimeCoordinates.PrimeFieldClosure p) N} (x₀ : LatticeExpression (Constraint ι V)) (l : List (LatticeExpression (Constraint ι V))) :
    q ∈ expressionSubmodule p dep N y (LatticeExpression.joinExpressions x₀ l) ↔ q ∈ expressionSubmodule p dep N y x₀ ∧ ∀ w ∈ l, q ∈ expressionSubmodule p dep N y w := by
  induction l with
  | nil => exact ⟨fun h => ⟨h, fun _ hw => absurd hw List.not_mem_nil⟩, fun h => h.1⟩
  | cons a l ih =>
    show q ∈ expressionSubmodule p dep N y a ⊓ expressionSubmodule p dep N y (LatticeExpression.joinExpressions x₀ l) ↔ _
    rw [Submodule.mem_inf, ih, List.forall_mem_cons]
    tauto

variable [Size2]

theorem gridExpression_submodule_le {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {n s k p : ℕ} [Fact p.Prime] {N : ℝ}
    {y : VertexInputIndex ι s (vertexInputBound ι n s k) → AuxiliaryBounds ι κ φ s → ℤ} (i : Fin s) :
    expressionSubmodule p (coordinateDepth ι κ φ n s) N y (ConstantTuple2.stageTupleConstraintJoin κ n i) ≤ expressionSubmodule p (coordinateDepth ι κ φ n s) N y (stageGridConstraintJoin κ n i) := by
  intro q hq
  unfold ConstantTuple2.stageTupleConstraintJoin at hq
  unfold stageGridConstraintJoin
  rw [mem_joinExpressions_iff] at hq ⊢
  refine ⟨hq.1, fun w hw => ?_⟩
  obtain ⟨g, -, rfl⟩ := List.mem_map.1 hw
  exact hq.2 _ (List.mem_map.2 ⟨extendGridIndex2 g, by simp, rfl⟩)

theorem substitution_statement_holds : RelationMonomialMembership := by
  intro h ι κ φ _ _ _ n s k c1 c2 finiteness_branch_of_auxiliary_results slotLabels widthFactor hPowerLower2 z ρ u p _ N y' hρ hy i B A radius15 h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := Sized2.substitution_statement_holds h ι κ φ n s k c1 c2 finiteness_branch_of_auxiliary_results slotLabels widthFactor hPowerLower2 z ρ u p N y' hρ hy i B A radius15 h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (gridExpression_submodule_le i) _ hA⟩

theorem frobenius_power_statement_holds : FrobeniusPowerMembership := by
  intro h ι κ φ _ _ _ n s k c1 c2 finiteness_branch_of_auxiliary_results slotLabels widthFactor hPowerLower2 z ρ u p _ N y' hu hy i f gg E A radius15 h₀ h₁ h₂ h₃
  obtain ⟨hm, hA⟩ := Sized2.frobenius_power_statement_holds h ι κ φ n s k c1 c2 finiteness_branch_of_auxiliary_results slotLabels widthFactor hPowerLower2 z ρ u p N y' hu hy i f gg E A radius15 h₀ h₁ h₂ h₃
  exact ⟨hm, sup_le_sup_right (gridExpression_submodule_le i) _ hA⟩

theorem constant_tuple_expression_membership : WittExpansionRemainderMembership := by
  intro h ι κ φ _ _ _ n s k c1 c2 finiteness_branch_of_auxiliary_results slotLabels widthFactor hPowerLower2 z ρ u p _ N y' hy i C A hInput radius15 h₀ h₁ h₂ h₃
  obtain ⟨S, hS, hm, hA⟩ := Sized2.constant_tuple_expression_membership h ι κ φ n s k c1 c2 finiteness_branch_of_auxiliary_results slotLabels widthFactor hPowerLower2 z ρ u p N y' hy i C A hInput radius15 h₀ h₁ h₂ h₃
  exact ⟨S, hS, hm, gridExpression_submodule_le i hA⟩

end ArithmeticCore.ConstantTuple2.CoordinateVanishing
