/- Reading edition
Packages finite-place facts into named statements, covering small integers at a place
above p, generic ultrametric shifts, chordal distance properties, embedding pseudometric
facts, swapped interval data and degree-zero units.
-/

import Mathlib
import P.AdditionalResults.A.ArithmeticAndBivariateIngredientStatements
import P.AdditionalResults.N.NonarchimedeanChordalDistanceFacts
import P.AdditionalResults.P.PrimeAdicDistanceBetweenEmbeddings

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TwoEmbeddingInterpolation

open NumberField

theorem P.finite_place_prime_bounds : Resultant3.hMulBound6 := fun _ _ _ w _ hp hwp =>
  ⟨fun _ h1 hn => P.nat_cast_eq_one_of_lt_prime w hp hwp h1 hn,
    fun _ _ hwv hwu => P.pow_degree_le_place_prime_of_lt_one w hp hwp hwv hwu⟩

theorem P.exists_ultrametric_generic_shift : Resultant3.BinaryPolynomial2 := fun _ _ _ w _ hp hwp _ _ a b hcard => by
  obtain ⟨c, -, -, hc⟩ := BinaryPolynomial2 w hp hwp Finset.univ (by simpa using hcard) a b
  exact ⟨c, fun i => hc i (Finset.mem_univ i)⟩

theorem P.chordal_distance_properties : Resultant3.hErrorNonneg2 := fun _ _ _ w a b c =>
  ⟨by rw [P.chordal_dist_affine, max_comm 1 (w a), max_comm 1 (w b)], P.chordalDist_le_one w _ _, P.chordalDist_comm w _ _,
    P.chordalDist_ultrametric w _ _ _ (P.affine_rep_ne_zero b), fun ha => P.chordalDist_lt_one_iff w ha⟩

theorem P.embedding_dist_pseudometric : Resultant3.embeddingDist_pseudometric_facts := fun _ _ _ _ _ _ _ _ D Λ a b c => by
  convert embeddingDist_pseudometric_facts D Λ a b c using 0

theorem P.swapped_interval_data_exists : Resultant3.exists_swapped_interval_data := fun _ _ _ _ _ _ _ _ Λ => exists_swapped_interval_data Λ

theorem P.pair_distance_zero_on_paired_image : Resultant3.PairDistanceEqZeroOnPairedImage := fun _ _ _ _ _ _ S τ x => pairDistance_pairedImage_eq_zero S τ x

end TwoEmbeddingInterpolation
