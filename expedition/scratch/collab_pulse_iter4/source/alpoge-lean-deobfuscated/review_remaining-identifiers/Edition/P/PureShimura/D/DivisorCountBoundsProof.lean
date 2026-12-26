/- Reading edition
Proves that powers of the divisor count are at most a constant times N and that two to the
number of prime factors is at most the divisor count.
-/

import P.PureShimura.P.PadicEmbeddingsAndNormBounds
import P.PureShimura.Q.QuantitativeAlgebraicGroupStatements

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds2.X
set_option autoImplicit false
noncomputable section
namespace PureShimura2.PadicLevelBounds.HasBoundedProjectiveCoords
open NumberField Finset
open Module (finrank)
open E (ComplexSubfield)
open GeometricPointStabilizers.HasBoundedProjectiveCoords (exists_complex_auto_extending)
variable {K : Type} [Field K]
open E.CompletionExtension Polynomial Filter Topology
open scoped IntermediateField
variable [NumberField K]
variable {l : ℕ} [hl : Fact l.Prime]
theorem divisor_count_bounds_core [PureShimuraBounds2.T.Sc] : PureShimura2.PadicLevelBounds.T.divisorCountBounds := fun k => ⟨(k ^ k) ^ 2 ^ k, fun N h => by
  rw [Nat.card_divisors h.ne']
  refine ⟨?_, pow_card_le_prod _ _ 2 fun p c => Nat.succ_le_succ ((Nat.prime_of_mem_primeFactors c).factorization_pos_of_dvd
    h.ne' (Nat.dvd_of_mem_primeFactors c))⟩
  obtain rfl | hK6 := k.eq_zero_or_pos
  · simpa using Nat.succ_le_of_lt h
  refine le_trans ?_ (Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.pow_pos hK6) ((card_le_card
    (s := N.primeFactors.filter (· < 2 ^ k)) fun p c => mem_range.2 (mem_filter.1 c).2).trans_eq (card_range _)))
    (Nat.prod_factorization_pow_eq_self h.ne').le)
  rw [Nat.prod_factorization_eq_prod_primeFactors, ← prod_const, prod_filter, ← prod_mul_distrib, ← prod_pow]
  refine prod_le_prod' fun p c => ?_
  generalize N.factorization p = a
  split_ifs with e
  · refine (Nat.pow_le_pow_left ((Nat.lt_mul_div_succ a hK6).trans_le (Nat.mul_le_mul_left k Nat.lt_two_pow_self)) k).trans ?_
    rw [mul_pow, ← pow_mul]
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right two_pos (Nat.div_mul_le_self a k)).trans
      (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors c).two_le a))
  rw [one_mul]
  exact (Nat.pow_le_pow_left Nat.lt_two_pow_self k).trans ((pow_right_comm 2 a k).trans_le (Nat.pow_le_pow_left (not_lt.1 e) a))⟩
end PureShimura2.PadicLevelBounds.HasBoundedProjectiveCoords
