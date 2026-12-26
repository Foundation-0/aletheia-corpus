/- Reading edition
Shows that for all sufficiently large primes the projective torus parametrization property
holds, and derives two further large-prime statements from it, one using an assumed
norm-form degree bound.
-/

import P.PureShimura.P.ProjectiveTorusParametrizationLemmas
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.P.PadicExpansionStatementInterfaces
import P.PureShimura.U.UniformFormRelationTheorems
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence.T
open Matrix PureShimura2.LatticeModel PureShimura2.LatticeModel.TriBits Witness K A MvPowerSeries
open normProduct (IsBoundedIsogeny translateWitt ratMatrixToComplex GaussianRayAgreement)
open Transfer4 (logT CoordDual queryKey)
variable {D : Datum2} {C : D.ThetaFamilyData} {p d M M' B : ℕ} [Fact p.Prime] {e : Environment D C p} {P Q Q' : CoordinateFamily e} {y y' : Vec2 D.n ℝ} {F F' : EnvironmentMatrix e}
  {a a' k k' : SquareMatrix D.n (HasBoundedProjectiveCoords p)} {α : SquareMatrix D.n ℚ} {c c' : GaussianRayAgreement e.w C e.s 3} {x x' : c.R →+* e.w.V} {g h h' κ : SquareMatrix e.s.N ℂ}
  {j Y : SquareMatrix e.s.N e.w.V} {Z : Vec2 e.s.N e.w.V} {z : Vec2 e.s.N ℂ}
section
variable (h3 : 3 < p)
include h3
end
namespace CompatibleModelSystem
variable (E : CompatibleModelSystem e)
include E
end CompatibleModelSystem
variable (ty : ParallelTransportUnique) (nat : TransportCompatibleWithPullback) (hgZero2 : GaugeNormalFormUnique) (fb : FrobeniusStructureUnique) (idealUnit : FiniteGrowthAlgebra.automorphismDecompStatement) (output : boundedFiberWitnesses) (red : LatticeModel.IsogenyRelationAxioms) (lx : FrameRigidityStatement)
include ty nat hgZero2 fb idealUnit output red lx
theorem torus_parametrization_large_primes : forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 14)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e _ => CompatibleModelSystem e := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := frobeniusData_of_inputs ty nat hgZero2 fb idealUnit output red D C g s
  obtain ⟨c2, -, h2⟩ := formRelation_properties_uniform ty nat hgZero2 fb idealUnit output red D C g s
  exact ⟨c1 + c2, by omega, fun p _ e q l => ⟨h1 p e q (by omega), lx, fun n =>
    ((h2 p e q (by omega)).1 _ _ n).imp_right fun a => a.2.2.2⟩⟩
theorem consequence_of_norm_form_bound (height_degree_relation : ThetaCoordinateCompatibility) : multivariableExpansionStmt := fun D C g s => (torus_parametrization_large_primes ty nat hgZero2 fb idealUnit output red lx D C g s).imp_of_const fun _ h => ⟨h.1,
  fun p _ e q l _ _ _ _ _ _ _ _ L u _ _ co _ _ => (h.2 p e q l).tensorEval height_degree_relation L u co⟩
theorem large_prime_lift_statement : wittFamilyParametrizationStmt := fun D C g s => by
  obtain ⟨c1, c0, h1⟩ := torus_parametrization_large_primes ty nat hgZero2 fb idealUnit output red lx D C g s
  obtain ⟨c2, -, h2⟩ := red D C g s
  refine ⟨c1 + c2, by omega, fun p _ e q l => ?_⟩
  have E := h1 p e q (by omega)
  refine ⟨fun P o => ?_, fun M k P y F L r => ⟨fun _ _ => rel_iff_exists_congruence E.monic_relation_bound L r, fun Q s _ => exists_network_of_change E.monic_relation_bound L r s,
    fun _ _ _ _ _ => exists_equalizer_translate E.monic_relation_bound L.2.1 r⟩, fun P h ignoreExtra => ?_⟩
  · obtain ⟨P', -, u, -, m, -⟩ := ((h2 p e q (by omega)).1 P o).1
    exact ⟨P'.a, P'.y, P'.E, fun M => ⟨m, 1, one_mem_levelSet, by rwa [one_mul]⟩⟩
  obtain ⟨i, c, x, j, a, f, u⟩ := id ignoreExtra
  have a : isLatticeAutomorphism e.H ⊤ j := ⟨a, fun _ _ _ => trivial⟩
  refine ⟨fun M k y F ⟨_, _, _, w⟩ => (product_coeff_iff_lower_triangular lx (eq_of_heightBound u w) (nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 i))
    (map_ringHom2 a _).1).2 (isWeightTriangular_map f _), fun z s => ?_⟩
  obtain ⟨Z, rfl, t⟩ := exists_nilpotent_of_block s
  rw [pow_one]
  have t := scheme_bound_of_valuation_and_height t p
  obtain ⟨x', Y, -, y, -, f'⟩ := exists_lift_weightTriangular_mul_inv (E.K ⊤) (bounded_descent_of_flatness u.1) E.isChartPlace_span_prime x (bounded_mul4 (adExp_preserves_of_irreducibleClosed E.hRelation3 (ad_cube_zero_neg t) fun _ _ => trivial) a) (pi_dvd_exp_neg_mul_of_weight_lt f)
  exact ⟨(E.mk' t i a f u y f').1, fun Q s => ⟨E.ignoreExtra t ignoreExtra s, fun _ => E.model_hom_ext_of_projection t ignoreExtra s⟩⟩
end PureShimura2.TangentSymplecticCorrespondence.T
