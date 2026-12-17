/- Reading edition
Combines two preliminary hypotheses with a logarithmic Wronskian valuation bound and
auxiliary curve estimates to derive the combined arithmetic conclusion.
-/

import P.GeometricBounds.C.ComputableUniformBoundFunction
import P.GeometricBounds.Q.QuantitativeHeightInequalityAssembly
import P.GeometricBounds.C.CurvesAuxiliaryEstimatesBundle
import P.GeometricBounds.M.MainConclusionsAssembly
import P.Arithmetic.A.AssembledExplicitInequalities

namespace ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
open ArithmeticModel ArithmeticCore.V.Vojta

theorem combined_bound_of_log_wronskian (p : LogJacobianAndSpanSteps) (s : Preliminaries) (forms2 : LogWronskianValuationBound) : ComputableUniformBound := by
  have c := Curves2.superelliptic_bound_steps
  have h := (height_inequalities_hold_above p s finite_place_facts c.baseData14 (c.compareInputs discr_root_formula finite_place_facts
    (good_reduction_reduction discr_root_formula finite_place_facts) c.baseData14 (c.leftInput3 discr_root_formula)
    (c.rightInput3 discr_root_formula) c.comparisonData5) forms2 (G := ProofSteps.heightThreshold5)
    (ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds.combined_computable_growth_bound.1.jump_iterate_step_bounded 3) fun _ => le_rfl).1 ProofSteps.explicit_inequalities_hold.2.2.1
  have eq : ackermannBound3 = jump2^[11] ProofSteps.heightThreshold5 := by
    rw [ackermannBound3, ProofSteps.heightThreshold5, V.Main7.strongAckermannBound, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply]
  have all : ∀ G : ℕ → ℕ, Computable G → ∀ i, Computable (jump2^[i] G) := fun G hG i => by
    induction i with
    | zero => exact hG
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact ExplicitBoundAssembly.counting_prerequisites.hRegular41 _ ih
  rw [ComputableUniformBound, eq]
  exact ⟨all _ ProofSteps.explicit_inequalities_hold.2.1 11, h _ fun _ => le_rfl⟩

end ArithmeticCore.MilnorWood2.CombinedExplicitBoundsForm
