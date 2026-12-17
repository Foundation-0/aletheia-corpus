/- Reading edition
Shows that any property implied by the good prime structure holds for all sufficiently
large primes, and uses this to establish the uniformization comparison statement for all
admissible charts.
-/

import P.PureShimura.G.GoodPrimeAdicLiftTransport
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.C.ChartLiftingAndCosetStatements
import P.PureShimura.C.ConnectionUniquenessProofs
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FrobeniusChartsAndTransfer.AdicChartLifts
open Matrix LatticeModel LatticeModel.TriBits
open PureShimura2.IsPrimrecBoundedIndex (FlatConnectionData withinBounds_zero transport_map connection_trans frobenius_congr_mod_p span_le_comap isChartPlace_span_p flat_connection_self EtaleIdentityChart eq_zero_of_mem_all_pow)
open Transfer4 (WeightedLieData)
open Ideal (span mem_span_singleton mem_span_singleton_self)
variable {n l m m' p N k : ℕ} {H : WeightedLieData n l} {μ : Fin l → ℤ} {Λ Λ' : FiniteGrowthAlgebra.AuxVar2 l} {R R' A B W : Type} [CommRing R] [CommRing R']
  [CommRing A] [CommRing B] [CommRing W] {a : LocalAlgebraicChart n m R} {b : LocalAlgebraicChart n m' R'} {x x' : R →+* A} {φ : A →+* A} {g g' G G' Y Γ : SquareMatrix n A}
  {Z Z' : Vec2 n A}
theorem core_structure_of_uniqueness (s : FiniteGrowthAlgebra.Std H) : PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition n).conj2 ((PureShimuraBounds2.Y.Condition l).conj2 (PureShimuraBounds2.Y.Condition H))) (PureShimuraBounds2.Y.affineLineGrading 3) PureShimuraBounds2.Y.Condition fun c => 0 < c ∧ ∀ (p : ℕ) μ, p.Prime → c < p → (∀ i, |H.wt i ⬝ᵥ μ| ≤ 1) → LiftingHypotheses p H μ := by
  obtain ⟨c, c0, h⟩ := normalized_inputs_for_large_primes s
  obtain ⟨c1, -, h1⟩ := PureShimura2.IsPrimrecBoundedIndex.frobeniusStructureUnique_holds _ _ H s
  obtain ⟨c2, -, h2⟩ := PureShimura2.IsPrimrecBoundedIndex.gaugeNormalFormUnique_holds _ _ H s
  refine ⟨c + c1 + c2, by omega, fun p μ hp u w => ?_⟩
  obtain ⟨o, E⟩ := h p μ hp (by omega) w
  refine ⟨hp, by omega, fun P => E _ _ P.2 (mem_span_singleton_self _), fun {A _ Λ g} P h => ?_, fun ok P hPCond f =>
    (((h1 _ p μ hp (by omega) w _ _ _ ok _ _ _ P hPCond).2 _ f).imp_right And.left), fun ok P z x =>
    (h2 _ p μ hp (by omega) w _ _ _ ok _ _ _ x (isChartPlace_span_p hp (by omega) P)).1 _ z⟩
  have E := E _ _ P.2 (mem_span_singleton_self _)
  have six_isUnit : IsUnit (2 * 3 : A) := by convert E.six_isUnit using 1; norm_num
  have γ : FiniteGrowthAlgebra.TaggedIndex H A := ⟨isUnit_of_mul_isUnit_left six_isUnit, isUnit_of_mul_isUnit_right six_isUnit, E.k, fun i hi => by
    have := congrArg (Int.castRingHom A).mapMatrix (s.ResidueVector i hi)
    rw [map_pow, map_zero, show ad H.L ℤ (Pi.single i 1) = _ from FiniteGrowthAlgebra.coeff_operator_eigen_eq i] at this
    rw [FiniteGrowthAlgebra.coeff_operator_eigen_eq]; exact this⟩
  obtain ⟨g', -, e⟩ := FiniteGrowthAlgebra.SecondAuxIndex.G_le_units γ h
  exact ⟨⟨(isUnit_iff_isUnit_det _).2 (isUnit_det_of_right_inverse e), FiniteGrowthAlgebra.SecondAuxIndex.isHomogeneous_of_mem γ h⟩, fun i j z => by_contra fun c =>
    z (FiniteGrowthAlgebra.SecondAuxIndex.mem_weightSpace_of_mem h i j c)⟩
theorem large_prime_weight_of_good_prime {Q : ∀ (_ : ℕ) {n l : ℕ}, WeightedLieData n l → (Fin l → ℤ) → FiniteGrowthAlgebra.AuxVar2 l → ℕ → Prop}
    (h : ∀ p n l (H : WeightedLieData n l) μ Λ c, LiftingHypotheses p H μ → Q p H μ Λ c) : forAllLargePrimesWeight (degree18 := (Nat.mul 30 (PureShimuraBounds2.Y.affineLineGrading 4))) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) Q :=
  fun n l H s => (core_structure_of_uniqueness s).imp_of_const fun c a => ⟨a.1, fun Λ p μ hp b w => h p n l H μ Λ c (a.2 p μ hp b w)⟩
namespace LiftingHypotheses
variable (K : LiftingHypotheses p H μ) (ok : a.withinBounds p H μ Λ) (P : TorsionApproximation p A)
include K ok P
end LiftingHypotheses
theorem lift_comparison_all_charts : CommutationTransferAlongCharts := PureShimura2.LatticeModel.forAllAdmissibleCharts.up ( large_prime_weight_of_good_prime fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ _ _ _ _ _ _ _ _ hInput fl f c _ _ _ _ P _ => K.uniformization_comparison ok P hInput fl f c)
end PureShimura2.FrobeniusChartsAndTransfer.AdicChartLifts
