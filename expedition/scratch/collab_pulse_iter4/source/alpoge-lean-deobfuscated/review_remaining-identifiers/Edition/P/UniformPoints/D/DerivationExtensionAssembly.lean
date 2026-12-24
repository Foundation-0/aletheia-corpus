/- Reading edition
Uses derivation preservation under étale adjunction and the valuation degree bound to construct a nonzero exceptional polynomial
of degree at most (s + 2)⁴. Where it evaluates to a unit, cancellation extends and the prescribed elements have valuation one.
-/

import P.UniformPoints.U.UniformFieldBoundStatements
import P.UniformPoints.H.HeightBoundedDerivationExtension

set_option autoImplicit false
namespace UniformPoints2.DerivationExtension.W
open IntermediateField Set

theorem bounded_exceptional_polynomial_of_degree_bound (eta : UniformBounds2.derivationPreservationEtaleAdjoin) (hDegreeBound31 : UniformPoints2.degreeBoundFromValuations) : UniformPoints2.W.BoundedExceptionalPolynomial := by
  classical
  rintro k K _ _ _ _ n s z θ T ⟨-, hz, top, hs, hT, hSpec, h⟩
  have top' : adjoin (adjoin k (range z)) {θ} = ⊤ := restrictScalars_injective k (by
    rw [adjoin_adjoin_left, union_singleton, top]
    rfl)
  have : FiniteDimensional (adjoin k (range z)) K := by
    have := adjoin.finiteDimensional (hz.isAlgebraic_field.isAlgebraic θ).isIntegral
    rw [top'] at this
    exact topEquiv.toLinearEquiv.finiteDimensional
  refine reduction_main hDegreeBound31 hz.1 hs eta top' T hT hSpec fun τ m => ?_
  obtain ⟨φ, hPhiMem, q⟩ := h τ (by simpa only [Finset.mem_insert] using m)
  refine ⟨φ, hPhiMem, fun O o => (le_mul_of_one_le_right' (UniformBounds2.one_le_height7 _ O)).trans (q O o), fun O o => le_trans ?_ (q O o)⟩
  rw [map_mul]
  exact mul_le_mul' le_rfl (UniformBounds2.valuation_le_inv_height ![τ] O 0)
end UniformPoints2.DerivationExtension.W
