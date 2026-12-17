/- Reading edition
Build an arithmetic model whose filtration preserves joins. Combine
it with degree theory, the estimates with constant 2000 and the
parameter characterization to obtain the field theory inputs.
-/

module

public import P.ZeroEstimates.L.LimitDataFromInputs
import P.Auxiliary.H.HardFineApproximationTheorem
import P.Analytic.F.FourModuleCombinedImport
import P.Auxiliary.P.PlaceConstructionAndConeInput
import P.Auxiliary.C.ConeInputBasicSupPreservation
import P.ZeroEstimates.U.UniformAuxiliaryDegreeEstimates
import P.Auxiliary.D.DegreeTheoryExistencePart2

@[expose] public section

noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory

theorem has_gaussian_filtration_model : AuxiliaryTheory.HasGaussianFiltrationModel :=
  let ⟨c⟩ := AuxiliaryTheory.SignedSumProduct.hard_fine_approx.minimalFlatData_nonempty
  AuxiliaryTheory.PlanarValuation.transportModel c

theorem exists_cone_preserving_basic_joins : ∃ A : ArithmeticModel, FiltrationPreservesJoins A := by
  obtain ⟨m⟩ := has_gaussian_filtration_model
  obtain ⟨m'⟩ := m.toPointModel2.nonempty_pairIndex_of_binary
  obtain ⟨P⟩ := m'.limitConstruction_nonempty
  obtain ⟨Z⟩ := P.limitConstruction_full_nonempty
  exact Z.exists_cone_input_sup_basic

theorem parameter_conditions_iff : StandardWindowConventions :=
  ⟨fun _ => rfl, fun _ _ _ => ⟨fun h => ⟨h.hScaledBound8, h.hEtaPos, h.hComponent9, h.loBound, h.hip⟩, fun ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, e⟩⟩⟩

theorem inputs_of_degree_estimates (hDegreeEstimates : ∀ (A : ArithmeticModel) (d : DegreeTheory A), d.DegreeEstimates 2000) : FieldTheoryInputs2 :=
  ⟨exists_cone_preserving_basic_joins, AuxiliaryTheory.degreeTheory_nonempty, hDegreeEstimates, parameter_conditions_iff⟩

theorem field_theory_inputs : FieldTheoryInputs2 := inputs_of_degree_estimates ZeroEstimates.BoxEstimates.degree_estimates_with_constant_2000

end ZeroEstimates
