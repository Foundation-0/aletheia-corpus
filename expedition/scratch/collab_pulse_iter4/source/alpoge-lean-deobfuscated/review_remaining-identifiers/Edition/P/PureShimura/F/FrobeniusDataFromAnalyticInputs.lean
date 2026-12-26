/- Reading edition
Assembles the analytic, finiteness, automorphism and reduction inputs into the full
Frobenius-lift data required by the correspondence framework, with uniform constants over
a chosen level.
-/

import P.PureShimura.F.FrobeniusLiftCorrespondenceSetup
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.T.TransportPackageFromTopInputs
import P.PureShimura.U.UniformChartSizeBound
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel.Witness
open Matrix TriBits K A
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex GaussianRayAgreement)
variable {D : Datum2} {C : D.ThetaFamilyData} {p d M M' M'' : ℕ} [Fact p.Prime] {e : Environment D C p} {P Q : CoordinateFamily e} {α : SquareMatrix D.n ℚ} {η : SquareMatrix D.n (HasBoundedProjectiveCoords p)}
  {a : GaussianRayAgreement e.w C e.s M} {b : GaussianRayAgreement e.w C e.s M'} {c c' : GaussianRayAgreement e.w C e.s 3} {h h' : SquareMatrix e.s.N ℂ} {φ : b.R →+* a.R} {Γ : SquareMatrix e.s.N a.R}
theorem frobeniusData_of_inputs (ty : ParallelTransportUnique) (nat : TransportCompatibleWithPullback) (hgZero2 : GaugeNormalFormUnique) (fb : FrobeniusStructureUnique) (idealUnit : FiniteGrowthAlgebra.automorphismDecompStatement) (output : boundedFiberWitnesses) (red : IsogenyRelationAxioms) : forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 12)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e _ => StructuralHypotheses e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := core_structure_of_uniqueness ty nat hgZero2 _ _ g.H g.hH.1
  obtain ⟨c2, -, h2⟩ := fb _ _ g.H g.hH.1
  obtain ⟨hHAux, h3⟩ := exists_uniform_chartSizeBound idealUnit g.hH.1
  obtain ⟨cRed, -, h4⟩ := red D C g s
  refine ⟨c1 + c2 + hHAux + cRed, by omega, ?_⟩
  rintro p _ e rfl l
  obtain ⟨-, r1, r2⟩ := h4 p e rfl (by omega)
  have w := output.2 p e.toLoc
  exact ⟨fun Λ => h1 Λ p _ fact_prime (by omega) (coe_add_le_add2 e.toTaggedSlotIndex), fun M a m x => (h2 ⊤ p _ fact_prime (by omega) (coe_add_le_add2 e.toTaggedSlotIndex) _ _ _ (bounded_descent_of_flatness m) _ _ x
    w.2.1 w.2.2.2.1).imp_right fun k G u => ⟨(k G u).1, (k G u).2.2⟩, ⟨hHAux, h3, isUnit_factorial_of_lt_prime3 fact_prime (by omega) w.2.1⟩, output,
    fun P c x h u η m => ⟨(r2 P c x h u).1 η m, (r2 P c x h u).2.2.2.2 η m⟩, fun P Q r => ((r1 P Q).2 r).2.2⟩
variable (E : StructuralHypotheses e)
include E
end PureShimura2.LatticeModel.Witness
