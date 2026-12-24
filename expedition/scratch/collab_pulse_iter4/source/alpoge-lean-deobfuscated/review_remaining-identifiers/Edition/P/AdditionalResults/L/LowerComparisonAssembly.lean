/- Reading edition
Identifies the derivation space in each degree after base change with
the span of the original space over the extended field. The proof
combines the two inclusions using adapted bases and Jacobian estimates.
-/

import P.AdditionalResults.L.LowerComparisonBaseChange
import P.AdditionalResults.P.PureTranscendentalGeneralTypeDescent
set_option autoImplicit false
namespace UniformBounds2.LowerComparisonBaseChange

theorem derivation_space_base_change_of_valuation_bounds (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (hJacobianOrBasis : UniformBounds2.jacobianBoundOrAdaptedBasis) (eta : UniformBounds2.derivationPreservationEtaleAdjoin) (derivInput : UniformBounds2.LocalSeparationAndMonogenicity) (hBaseChange : UniformBounds2.BaseChangeProperties2) (fin : UniformBounds2.TaggedSpanBound) : UniformBounds2.DerivationSpaceBaseChange := by
  intro k F L _ _ _ _ _ _ _ _ K _ _ j ge fr σ _ _ z D D' m f f'
  refine reduction_main ?_ fin hBaseChange ge fr f f' hDualDerivations hAdaptedBasisProps hJacobianOrBasis eta derivInput
  intro k F L _ _ _ _ _ _ _ _ K _ _ j σ _ _ z t
  exact ⟨fun r => ValuationDescent2.vertexProduct r.1 r.2 t, fun _ _ d d' => ValuationDescent2.composeLeft j t d.dual d'.dual⟩
end UniformBounds2.LowerComparisonBaseChange
