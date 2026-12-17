/- Reading edition
Establishes, for all lifted charts and large primes, a uniformization comparison
statement, deriving it from the good prime structure via the large prime propagation
lemma.
-/

import P.PureShimura.W.WeightGapDivisibilityFiltration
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
variable {s : ℤ} {c : A} {u : SquareMatrix n A} {ν : Fin l → ℤ}
theorem lifted_chart_comparison : FrobeniusMatrixNormalForm := PureShimura2.FrobeniusChartsAndTransfer.ForAllLiftedCharts.up ( large_prime_weight_of_good_prime fun _ _ _ _ _ _ _ K _ _ _ _ _ _ _ _ _ _ w hwSpec _ I _ _ _ _ _ P hPSpec f =>
  ⟨K.exists_exp_factorization I.ok.1 P I.ok.2.2 f, fun _ q _ h => have := P.2
    (K.upper_and_transfer_of_level I.ok.1 P I.ok.2.2 f q w.2.1 (uniqueLift (mem_span_singleton_self _) (exists_pth_power_mod_p w) (frobenius_congr_mod_p hPSpec hwSpec)) h).2⟩)
end PureShimura2.FrobeniusChartsAndTransfer.AdicChartLifts
