/- Reading edition
Combines algebraic and valuation hypotheses to derive residue separation, local
approximation and the two cases of the bounded prime family statement.
-/

import P.SpecialPoints.S.SpecializationModelConstruction
import P.PureShimura.E.EffectiveTowerConstruction
import P.PureShimura.T.TowerPrimeCoverBounds
import P.PureShimura.V.ValuationFiberSeparation
import P.PureShimura.I.InertiaSeparationApproximation
import P.PureShimura.R.ResidueSeparationFromInputs
import P.SpecialPoints.E.EffectiveNullstellensatzExponents
import P.SpecialPoints.R.RootSizeAndBoundedInertia

set_option autoImplicit false
namespace PureShimuraBounds2.EffectiveResidueSeparation
open PureShimura2 PureShimura2.H

theorem linear_combination_not_torsion (q : ThetaEquations) (h : SlotPermutationRigidity) : explicitStabilizerConstants := SpecializationSeparation.effective_stabilizer_bounds_assembly iterate_le_ack_bound norm2 bounded_specialization_exists CoordPolynomial.local_homogeneous_map_bounds q h
theorem compare_of_coordinate_dependence (s : GaloisConjugationStatement) (h : SlotPermutationRigidity) (t : KummerInertiaRootGeneration) (p : DifferenceCoefficientValuationBound) : LocalLogApproximationAndSeparation := LocalExpansionGalois.BoundedDatumAssembly.compare_of_coordinate_dependence norm2 s h t p IsNoetherNormal.key_lemma_holds
theorem main_statement_of_component_inputs (q : ThetaEquations) (h : SlotPermutationRigidity) (s : GaloisConjugationStatement) (c : Siegel2.uniformHeightOrSubspace.CartanConjugacy) (g : Siegel2.uniformHeightOrSubspace.boundedFieldExtensionStatement) : ResidueSubspaceFamily true := U.secondary_branch_inert_case iterate_le_ack_bound CoordPolynomial.bounded_inertia_and_extension (linear_combination_not_torsion q h) s c g
theorem residue_separation_of_auxiliary_bounds (q : ThetaEquations) (h : SlotPermutationRigidity) (s : GaloisConjugationStatement) (t : KummerInertiaRootGeneration) (p : DifferenceCoefficientValuationBound) (b : Siegel2.uniformHeightOrSubspace.boundedCommonFieldExtension) (g : Siegel2.uniformHeightOrSubspace.boundedFieldExtensionStatement) : ResidueSubspaceFamily false :=
  otherPrimeFamily_holds iterate_le_ack_bound bounded_algebraic_relation norm2 bounded_specialization_exists mono CoordPolynomial.bounded_inertia_and_extension (linear_combination_not_torsion q h) (compare_of_coordinate_dependence s h t p) b g

end PureShimuraBounds2.EffectiveResidueSeparation
