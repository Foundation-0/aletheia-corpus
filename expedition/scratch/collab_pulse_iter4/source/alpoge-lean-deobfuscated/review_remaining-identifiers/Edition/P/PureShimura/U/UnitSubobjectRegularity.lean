/- Reading edition
Defines a large prime statement that unit subobject elements are weight lower triangular
with regular determinants after any base change where p is regular, and proves it holds.
-/

import P.PureShimura.A.AdicLiftsAndAlgebraicity
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.L.LargePrimeNormalizationBound
import P.PureShimura.U.UniformLargePrimeQuantifiers
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.ChartAmalgamation
open Matrix LatticeModel LatticeModel.TriBits centralizerSet
open Ideal (mem_span_singleton mem_span_singleton_self)
open Ideal.Quotient (mk)
variable {p : ℕ} {R S A B W : Type} [CommRing R] [CommRing S] [CommRing A] [CommRing B] [CommRing W] {m : ℕ} {U V T : degreeFactor2 p W m}
  {β : A →+* B}
def UnitSubobjectRegularLargePrimes : Prop := forAllLargePrimesWeight (degree18 := (PureShimuraBounds2.Y.affineLineGrading 2)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun p _ _ H μ _ _ => ∀ (A : Type) [CommRing A], TorsionApproximation p A → LatticeModel.TriBits.TaggedIndex H μ A ∧ ∀ (σ : A →+* A) N, ∀ x ∈ PeriodData p H μ σ N,
  isWeightTriangular H μ x ∧ ∀ (B : Type) [CommRing B] (j : A →+* B), IsRegular (p : B) → IsRegular (x.map j).det
theorem unit_subobject_regular : UnitSubobjectRegularLargePrimes := fun _ _ H s => (normalized_inputs_for_large_primes s).imp_of_const fun c g => ⟨g.1, fun _ p μ hp l w A _ pa => by
  have G := (g.2 p μ hp l w).2 A _ pa.2 (mem_span_singleton_self _)
  have γ : FiniteGrowthAlgebra.TaggedIndex H A := ⟨isUnit_of_mul_isUnit_left (y := 3) (by norm_num; exact G.six_isUnit),
    isUnit_of_mul_isUnit_left (y := 2) (by norm_num; exact G.six_isUnit), G.k, fun i hi => by
      have := congrArg (Int.castRingHom A).mapMatrix (s.ResidueVector i hi)
      rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from FiniteGrowthAlgebra.coeff_operator_eigen_eq i] at this
      rw [FiniteGrowthAlgebra.coeff_operator_eigen_eq]; exact this⟩
  refine ⟨G, ?_⟩
  rintro σ N _ ⟨ν, k, ⟨h, -⟩, -, rfl⟩
  refine ⟨isWeightTriangular_mul (diagonal_isWeightLowerTriangular _) (finite_coord_valuations_below_one fun i j => not_imp_comm.1 ((γ.G_le_heightSubmodule h).2 i j)), fun B _ j r => ?_⟩
  rw [Matrix.map_mul, det_mul, map_weightPowerDiagonal, diagScale, det_diagonal, Finset.prod_pow_eq_pow_sum]
  exact (r.pow _).mul (isUnit_det2 ((γ.mem_lieAut_of_mem_G h).1.map j.mapMatrix)).isRegular⟩
end PureShimura2.FrobeniusChartsAndTransfer.ChartAmalgamation
