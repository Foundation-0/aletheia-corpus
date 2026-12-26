/- Reading edition
Combines the segment output bound with growth, environment, and auxiliary quantitative
hypotheses to establish a scheme-dependent conclusion after ninety-nine iterations.
-/

import P.SpecialPoints.Q.QuantitativeReductionStatements
import P.SpecialPoints.B.BoundedLieModelsAndEnvironmentAssembly
import P.SpecialPoints.U.UniformThetaTransportRequirements
import P.SpecialPoints.A.AckermannLevelLowerBounds

set_option autoImplicit false
namespace PureShimuraBounds2.QuantitativeReduction
open PureShimura2
theorem iterated_reduction_of_segment_bounds (x : BoundedReductionWitnessesFromFrobenius) (w : AnalyticNumberTheoryInputs.ZetaAndFrobeniusBounds) (a : X.AbsoluteConstantsBoundedAtLargeScale) {F : ℕ → ℕ} {S : Scheme2} (g : MonotoneWithAckermannLowerBound F) (k : J.DominatesAckEight F) (n : ExplicitInequalities2 F S) (e : hasUniformReductionData F S)
    (c : X.uniformPeriodModelSizeTransfer F) (s : X.DoubleCoverWithSmallBoundary F S) (d : X.uniformRestrictedStabilizerBound F) (h : X.uniformThetaTransportBound F S) (m : X.GaloisEquivThetaRatios F S) : X.UniformPrimeReductionWitnessBound (hxPolar F) S := fun D R r₀ _ u v r2 l => by
  have l1 := J.le_ground_apply g R
  have u1 := BoundedMatrixModels.bounded_datum_mono u l1
  have hAckLe : ack 8 (F (F R)) ≤ hxPolar F R := (k _).trans (BoundedMatrixModels.iterate_le_iter_ninety_nine g (k := 3) (by decide))
  obtain ⟨⟨c₁, c₂, a1, ζ, a2, a3⟩, b⟩ := x w S D (F (F R)) r₀ v ⟨a _ (u1.1.trans (J.le_ground_apply g _)), e D _ u1 v,
    (n.nm D 3 _ u1 ⟨by decide, dvd_rfl, le_trans (by decide) u1.1⟩).ζ, fun t => ⟨s D _ (c D R u v t), d D _ (c D R u v t), h D _ (c D R u v t),
      fun j => m D _ j u1⟩⟩ r2 (l.trans (l1.trans (J.le_ground_apply g _)))
  exact ⟨⟨c₁, c₂, a1.trans hAckLe, ζ, Setup6.height_bound_mono6 a2 hAckLe, a3⟩, fun t => (b t).imp fun _ y => y.imp fun _ y => ⟨y.1.trans hAckLe, y.2⟩⟩
end PureShimuraBounds2.QuantitativeReduction
