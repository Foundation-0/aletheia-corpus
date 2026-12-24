/- Reading edition
Uses product data and coefficient reduction to prove bounded product and reduction
statements with an iterated growth function.
-/

import P.SpecialSubvarieties.D.DescentTreeIngredients
import P.SpecialSubvarieties.B.BoundedLieRepresentationExistence
import P.SpecialSubvarieties.P.ProductDatumHeightBounds
import P.SpecialSubvarieties.J.JoinOrbitDenominatorBound
import P.SpecialPoints.I.IntegralDescentBoundStatements

set_option autoImplicit false
namespace ShimuraComponentBounds.DomainPointBounds
open PureShimura2 PureShimuraBounds2 PureShimuraBounds2.K
variable {F : ℕ → ℕ} (g : MonotoneWithAckermannLowerBound F)
include g
theorem product_bound_iter (pd : LinearGroup.ProductDatumExists) : boundedProductDatum (hxPolar F) := fun D D' R a b =>
  let ⟨E, e, h⟩ := pd D D'; ⟨E, e, h, ValuationMatrixBounds.bounded_datum_mono2 (bounded_product_datum3 h a b) (le_affineLineGrading_of_le (scaleOfGrowthBound g a.1) (R + R) 99)⟩
theorem main_reduction (pd : LinearGroup.ProductDatumExists) (l1 : Siegel2.coefficientNorm2) (locUnif : Siegel2.LocalUniformization) (pt : HermitianTransfer.DomainPointsHaveHermitianLifts) (on : HermitianTransfer.HermitianPointsHaveDomainLifts) : ExpansionContextExists2 (hxPolar F) := fun _ D R l s => by
  obtain ⟨G, ρ, π, t, v, h⟩ := exists_bounded_representation4 l1 locUnif pt on l s.1
  obtain ⟨E, e, p⟩ := pd G D
  have w : A 74 R + A 74 R ≤ hxPolar F R := (le_affineLineGrading_of_le (hcLe3 s.1) ((hcLe3 s.1).affineLineGrading 74 + (hcLe3 s.1).affineLineGrading 74) 75).trans (aLeM g (n := 99) (by omega) R)
  have u := ValuationMatrixBounds.bounded_datum_mono2 s (P.le_ack_iterate2 74 R)
  have o := le_of_add_le_left w
  exact ⟨⟨D, G, E, ρ, π, e, t, p⟩, rfl, ValuationMatrixBounds.bounded_datum_mono2 u o, ValuationMatrixBounds.bounded_datum_mono2 v o, ValuationMatrixBounds.bounded_datum_mono2 (bounded_product_datum3 p v u) w, fun i => ValuationMatrixBounds.rational_matrix_bound_mono2 (h i) o⟩
theorem coefficient_reduction_iter (scaleChain : Ackermann2.UniformProjectionAndSpanExponentBound) (red : PureShimuraBounds2.AdaptedPolynomialBasis F) : JoinLevelBound (hxPolar F) := fun D R s _ _ _ u v w ⟨_, a, d⟩ ⟨_, b, e⟩ =>
  let ⟨_, c, h⟩ := scaleChain D R s.1 ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩
  sup_orbit_bound g c (fun U X k => (h U X k).1) red s u v w a d b e
end ShimuraComponentBounds.DomainPointBounds
