/- Reading edition
Transfers statements from the number field integrality setting to the torsion
uniformization setting, converting between the two hypothesis packages and adjusting the
bounding function accordingly.
-/

import P.SpecialPoints.B.BoundedAlgebraicArithmeticAndLargePrimes
import P.SpecialPoints.S.SupplementaryBoundStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.M
open PureShimura2 PureShimura2.MatrixGroup PureShimura2.Lattice3 Matrix
variable {F : ℕ → ℕ} {S : Scheme2} (g : MonotoneWithAckermannLowerBound F) (sp : LatticeExpressionJoinBound.BoundedSpanningSetComparison F) {D : Datum2} {c : Vec2 D.n ℝ} {𝔱 : RationalSubspace D.n} {R : ℕ}
theorem norm_bound_of_explicit_inequalities (h : ExplicitInequalities2 F S) : BoundedDomainPlaneNorm F S := fun D _ R e s M l => e ▸ h.nm D M R s l
include sp
theorem AdmissibleData3.hPowSevenLe (h : AdmissibleData3 D c 𝔱 R) : LatticeExpressionJoinBound.boundedPointAndTorus R D c 𝔱 := ⟨h.1, h.2.1, (sp R _ 𝔱 h.1.1 h.1.2.1.1).2 h.2.2.2, LatticeExpressionJoinBound.has_bounded_coords_iff.1 h.2.2.1⟩
theorem poly_indep_of_linear_indep (progression2 : LatticeExpressionJoinBound.BoundedSubspaceCount F) : BoundedWeightEigenbasis F := fun D c 𝔱 R h => (progression2.1 D c 𝔱 R (h.hPowSevenLe sp)).2.2
include g
theorem torsionUniformization_of_boundedPoint (h : LatticeExpressionJoinBound.boundedPointAndTorus R D c 𝔱) : AdmissibleData3 D c 𝔱 (F R) :=
  ⟨isBoundedDatum_mono2 h.1 (g.le_apply_self R), h.2.1, coords_bounded_mono (LatticeExpressionJoinBound.has_bounded_coords_iff.2 h.2.2.2) (g.le_apply_self R), (sp R _ 𝔱 h.1.1 h.1.2.1.1).1 h.2.2.1⟩
theorem bounded_representation_of_integral (hBaseRep : LatticeExpressionJoinBound.ExistsBoundedBaseRep F) : ExistsBoundedBaseRep F := fun D 𝔱 R o h => (hBaseRep D 𝔱 R h.1 (h.hPowSevenLe sp).2.2.1 o).imp fun _ k =>
  ⟨o, rowSpans_mono h.2.2.2 (g.le_apply_self R), fun i => LatticeExpressionJoinBound.has_bounded_coords_iff.2 (k.1 i), fun i j => int_cast (k.2 i j)⟩
theorem base_change_witness_transfer (unitaryLieAlgebra : LatticeExpressionJoinBound.ExistsBoundedSubdomainData F) : ExistsBoundedSubdomainData (hxPolar F) := fun D c 𝔱 R h U r =>
  let ⟨D₁, baseIndex10, φ, z, l, a, b, e, f⟩ := unitaryLieAlgebra D c 𝔱 U R (h.hPowSevenLe sp) r
  ⟨D₁, baseIndex10, φ, z, l, (torsionUniformization_of_boundedPoint g sp ⟨a, l.one.1.1, b, LatticeExpressionJoinBound.has_bounded_coords_iff.1 a.2.2⟩).up (g.hMax2 2), matrix_bounded_mono (fun i j => int_cast (e i j)) (g.hMax2 1),
    coords_bounded_mono (LatticeExpressionJoinBound.has_bounded_coords_iff.2 f) (g.hMax2 1)⟩
theorem zero_weight_witness_transfer (tr : LatticeExpressionJoinBound.BoundedAbelianLieExtension F) (isFormula_set_eq : LatticeExpressionJoinBound.BoundedToriAndFrameReductions F) : BoundedSpecialPointAndAdmissibleData (hxPolar F) := fun D R s => by
  refine ⟨?_, fun k => (isFormula_set_eq D R s k).1.imp fun _ h => (torsionUniformization_of_boundedPoint g sp h).up (g.hMax2 2)⟩
  obtain ⟨y, -, 𝔱, a, b, -, e⟩ := tr D R Set.univ s isOpen_univ (fun _ _ _ _ _ _ => trivial) ⟨_, trivial, mem_connectedComponentIn D.mem⟩
  have le : D.partner y ≤ 𝔱 := sInf_le a.2
  refine ⟨y, ⟨a.1, Submodule.span_eq_bot.2 ?_⟩, coords_bounded_mono (LatticeExpressionJoinBound.has_bounded_coords_iff.2 e) (g.hMax2 1)⟩
  rintro _ ⟨x, hx, x', hx', rfl⟩
  exact L.mem_centralizer_iff2.1 (b.ge (le hx')) x (le hx)

end PureShimuraBounds2.M
