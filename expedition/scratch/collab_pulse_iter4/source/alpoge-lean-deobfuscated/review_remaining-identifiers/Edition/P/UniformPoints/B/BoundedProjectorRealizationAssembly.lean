/- Reading edition
Derives ValuationCancellation from analytic frame coordinates, adapted bases and extension of integrality. The two
conclusions give preservation of the valuation ring and the bound v(δc) ≤ v(c) under their respective hypotheses.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.V.ValuationsOfJacobiansAndDerivations
set_option autoImplicit false

namespace UniformPoints2.JacobianValuationBounds.W

theorem valuation_cancellation_of_adapted_basis (hDualDerivations : UniformBounds2.DualDerivationsAndJacobianChange) (hAdaptedBasisProps : UniformBounds2.adaptedBasisProperties) (shiftDerivation : UniformBounds2.DerivationIntegralityExtends) : UniformPoints2.W.ValuationCancellation := fun _ _ _ _ _ _ fg _ _ _ _ _ δ ⟨_, _, _, d, m⟩ =>
  ⟨fun R a t h x _ => (derivation_mem_and_valuation_le hDualDerivations hAdaptedBasisProps shiftDerivation fg d δ fun j n => (h _ (h _ (a _ (m j n))).2).1).1 R t h x,
    fun β hBetaMem hBetaVal a => (derivation_mem_and_valuation_le hDualDerivations hAdaptedBasisProps shiftDerivation fg d δ fun j n => a _ (m j n)).2 β hBetaMem hBetaVal⟩

end UniformPoints2.JacobianValuationBounds.W
