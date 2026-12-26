/- Reading edition
Combines coordinate weights, analytic inputs, a Gauss norm product statement, subspace
density and a linear form input into the specialization statement for the field-bound
framework.
-/

import P.UniformPoints.S.SpecializationOfGeneralTypeSubfields
import P.UniformPoints.V.ValuationLiftOfIndependence
set_option autoImplicit false
namespace UniformPoints2.ValuationBoundAssembly.S
open Set IntermediateField
theorem specialization_bound_of_inputs (hBaseInput21 : UniformBounds2.ValuationExtensionExistence) (dvr_of_transcendence_center : UniformBounds2.adaptedBasisProperties) (gauss_norm_mul : UniformBounds2.gaussLemmaStatement) (sub : UniformBounds2.GeneralTypeStableUnderBaseChange) (blockLinearForm : UniformBounds2.GeneralTypeBasisSpecialization) : UniformPoints2.S.generalTypeSpecializes := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j _ fg fr π ρ σ _ _ _ β i p η w w' top le n hN hnSpec _ gt
  have : IsScalarTower k (adjoin F (range w')) L := .of_algebraMap_eq fun _ => rfl
  exact general_type_of_specialization hBaseInput21 dvr_of_transcendence_center gauss_norm_mul sub blockLinearForm fg fr top (fun P e => RingHom.mem_ker.1 (le (RingHom.mem_ker.2 e))) (UniformBounds2.ValuationSpecialization.gen w')
    (fun O u m h o => valuation_sub_ratio_lt_one_of_coeff_close u m β (fun l => h (i (some o) l)) (fun l => h (i none l)) n) hN (fun q => hnSpec (q.map' (f := (adjoin F (range w')).val) Subtype.val_injective)) gt
end UniformPoints2.ValuationBoundAssembly.S
