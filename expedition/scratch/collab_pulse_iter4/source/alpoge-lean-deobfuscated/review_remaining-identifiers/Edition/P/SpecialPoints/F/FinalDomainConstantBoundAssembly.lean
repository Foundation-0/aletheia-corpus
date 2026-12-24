/- Reading edition
Combines uniform genus estimates, growth assumptions, and two auxiliary results to derive
the domain constant bound for the transformed growth function.
-/

import P.SpecialPoints.I.IteratedGrowthConstantEstimates
import P.SpecialPoints.D.DomainBoundTransfer
import P.SpecialPoints.I.IntegralDescentBoundStatements

set_option autoImplicit false
namespace PureShimuraBounds2.UniformConstantBounds
open PureShimura2

theorem exit (kf : K.boundedPrimitiveElementStatement) (binaryEncode : Setup6.traceDescentBounds) (sg : UniformGenusBound) {F : ℕ → ℕ} {S : Scheme2} (f : SiegelAndGaloisRepresentationInputs S) (g : MonotoneWithAckermannLowerBound F) (lc : LocalizedEtaleBounds.BoundedValuationDuality F) (i : X.transfersDomainBound F S)
    (e : X.uniformPeriodConsequence F S) : Ackermann2.DomainConstantBound (hxPolar F) S := fun D U₀ R h => by
  have i := i D U₀ R h
  obtain ⟨-, _, _, ⟨s, -⟩, -⟩ := h
  exact (combined_bound_by_iterate_98 kf binaryEncode sg f g lc D U₀ _ (le_trans (Setup6.hundred_le_lam s.1) (g.le R)) i (e D R s)).imp fun _ p =>
    ⟨p.1.trans_eq (Function.iterate_succ_apply F 98 R).symm, p.2⟩
end PureShimuraBounds2.UniformConstantBounds
