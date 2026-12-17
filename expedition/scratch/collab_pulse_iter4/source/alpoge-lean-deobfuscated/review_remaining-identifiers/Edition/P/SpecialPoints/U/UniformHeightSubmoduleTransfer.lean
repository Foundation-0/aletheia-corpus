/- Reading edition
Defines a uniform condition on the objects assigned to bounded data and transfers two
auxiliary conclusions to that setting with enlarged growth bounds.
-/

import P.SpecialPoints.Z.ZilberPinkCoreStatementFamily
import P.SpecialPoints.U.UniformPeriodAndAuxiliaryPrimeBounds
import P.SpecialPoints.A.AckermannIterationScaleCalculus

set_option autoImplicit false
namespace PureShimuraBounds2.heightSubmodule
open PureShimura2 Setup6
def UniformAssignedObjectBounds (F : ℕ → ℕ) (S : Scheme2) : Prop := ∀ D R, isBoundedDatum D R → isAdmissibleRange F (S.C D) (F R)
def UniformObjectBoundsReduction : Prop := ∀ F S, MonotoneWithAckermannLowerBound F → ExplicitInequalities2 F S → ValuationMatrixBounds.IsSpecialPoint F → ThetaChartSetup.TorsionEmbeddingInputs F → ThetaChartSetup.CanonicalThetaValueBounds F S → ThetaChartSetup.WronskianPowerRepresentation F S → UniformAssignedObjectBounds (hxPolar^[3] F) S
variable {F : ℕ → ℕ} {S : Scheme2}
theorem scheme_bound_of_valuation_and_height (scaleChain : BlockStatementFamily) (g : MonotoneWithAckermannLowerBound F) (i : UniformAssignedObjectBounds F S) : X.uniformCoordinateSystemBound (hxPolar (hxPolar F)) S := fun D R s => by
  obtain ⟨ζ, a, z, m, l, c, l', h⟩ := scaleChain F g D _ _ (i D R s)
  have e : hxPolar F (F R) ≤ hxPolar (hxPolar F) R := ((J.ground_iterate99 g).mono (J.ground_le_iterate99 g R)).trans (J.ground_iterate_mono_count (J.ground_iterate99 g) (a := 2) (b := 99) (by decide) R)
  exact ⟨ζ, height_bound_mono6 a e, z, m, l.trans e, c, l'.trans e, h⟩
theorem transfer_uniform_witness_bound (hProd5 : GaloisEquivThetaRatios) (g : MonotoneWithAckermannLowerBound F) (i : UniformAssignedObjectBounds F S) : X.GaloisEquivThetaRatios (hxPolar F) S := fun D R k s f =>
  (hProd5 F D _ _ k (i D R s) f).imp fun _ h => ⟨height_bound_mono6 h.1 (nat_le_iterate_of_bound g (by decide)), h.2⟩
end PureShimuraBounds2.heightSubmodule
