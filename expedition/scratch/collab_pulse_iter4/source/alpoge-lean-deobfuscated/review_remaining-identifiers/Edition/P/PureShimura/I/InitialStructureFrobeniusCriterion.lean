/- Reading edition
Derives the initial structure and Frobenius criterion for lifted charts from a lifting
property and a chart derivation basis, via the good prime structure at large primes.
-/

import P.PureShimura.A.AdicFrobeniusLiftCharts
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.G.GoodPrimeWeightPropagation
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
variable {U V : degreeFactor2 p W m} {σ : W →+* W}
local notation "mk" => Ideal.Quotient.mk
namespace LiftingHypotheses
variable (K : LiftingHypotheses p H μ) (ok : a.withinBounds p H μ ⊤)
include K ok
variable (el : liftingProperty) (auxInput5 : ChartDerivationBasis) (w : IsPadicHenselRing p W) (ignoreExtra : Lift p σ)
include el auxInput5 w ignoreExtra
end LiftingHypotheses
theorem initial_structure_frobenius_criterion (el : liftingProperty) (auxInput5 : ChartDerivationBasis) : InitialStructureAndFrobeniusCriterion := PureShimura2.FrobeniusChartsAndTransfer.ForAllLiftedCharts.up ( large_prime_weight_of_good_prime fun _ _ _ _ _ _ _ K _ _ _ _ ok _ _ e _ _ w ignoreExtra => by
  subst e
  exact ⟨K.exists_chart_instance_of_unit ok el auxInput5 w ignoreExtra, fun _ I => ⟨K.exists_extension_along_map el auxInput5 w ignoreExtra I, fun _ _ _ z _ => K.weight_lower_iff_frobenius_comm ok I z⟩⟩)
end PureShimura2.FrobeniusChartsAndTransfer.AdicChartLifts
