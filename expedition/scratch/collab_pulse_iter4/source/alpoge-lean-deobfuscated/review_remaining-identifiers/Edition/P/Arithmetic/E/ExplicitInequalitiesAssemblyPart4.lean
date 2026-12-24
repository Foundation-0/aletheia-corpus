/- Reading edition
The first theorem supplies the proof inputs for the explicit inequalities.
The file bounds weakAckermannBound g by ack 17 (g + 5) and applies the
family estimate to a singleton to show that a log form is divisorial.
-/

import P.Arithmetic.P.ProofPipelineAssembly
import P.Arithmetic.E.ExplicitIdealSheafHeightBoundsPart2
import P.Vojta.T.TranscendenceDegreeOverRationals
import P.Vojta.R.RationalDerivationsFromDifferentials
import P.Vojta.D.DerivationCoordinatesForPluriForms

namespace ArithmeticCore.ProofSteps
open StatementData ArithmeticCore.V ArithmeticCore.V.SchemeSetting2 ArithmeticCore.ExtendedVars.CombinedExplicitBoundsForm.ExplicitGrowthBounds

theorem explicit_inequality_inputs : ProofInputs where
  logDeriv6 := TensorValuationExtension.algebraic_control_from_root_bounds TensorValuationExtension.simple_root_log_derivative_bound TensorValuationExtension.separated_root_coeff_bound TensorValuationExtension.nearest_root_critical_point
  closure := TensorValuationExtension.derivation_lift_to_algebraic_closure
  dual := LogJacobianBounds.finite_dual_derivations_exist
  monic := Vojta.Field.generator_bound_holds
  count := importedCharts.trunc_count_properties
  trdeg := trdeg_over_rational
  basis := rational_derivation_basis
  evaluation := pluriform_evaluation_of_basis

theorem explicit_inequalities (p : ExplicitInequalitySteps) : ExplicitInequalities2 :=
  explicit_atlas_bounds_holds Complete2.counting_prerequisites ExplicitBoundAssembly.counting_prerequisites EffectiveDerivationBounds.derivation_height_steps Complete2.basicSubs Complete2.IdealSheafHeightBounds.ideal_sheaf_inputs explicit_inequality_inputs p
    intermediate_growth_bound combined_computable_growth_bound

theorem effective_bound_le_ack (g : ℕ) : weakAckermannBound g ≤ ack 17 (g + 5) := ExplicitBoundAssembly.iterate_jump_le_ack 3 g

theorem component_of_family {P : Pair} {m k t N : ℕ} {u : Fin t → P.K} {f : Fin N → P.K}
    (h : EffectiveHeights.IsGaussianWitness P m k u f) (i : Fin N) : IsDivisorialForm2 P m k (f i) := fun O b hO hx =>
  have ⟨I, h₁, h₂, h₃⟩ := h O b (fun q => hO.1 q) hx
  ⟨u ∘ I, h₁, h₂ i, h₃⟩

theorem importedLogFormsAreDivisorialProof {P : Pair} {m k : ℕ} {f : P.K} (h : P.IsLogForm2 m k f) :
    IsDivisorialForm2 P m k f :=
  have ⟨_, _, _, _, _, _, _, hu⟩ := EffectiveHeights.log_form_bounded_presentation P m k 1 (fun _ => f) fun _ => h
  component_of_family hu 0

end ArithmeticCore.ProofSteps
