/- Reading edition
Identifies the place induced by a compatible p-adic embedding and compares its valuation
with the embedded norm at both weak and strict unit thresholds.
-/

import P.AdditionalResults.P.PadicEmbeddingPrimesAndValuations
import P.AdditionalResults.A.AbelianVarietyPointsAndFinitePlaces

namespace Hypotheses.PlaceValuationNormComparison

open NumberField AbelianVarietyArithmetic IsDedekindDomain WithZero
variable {K : ComplexSubfield} [NumberField K] {w : FinitePlace6 K}

theorem induced_place_eq (E : CoordinateRankEmbedding w) : ArithmeticAuxiliaries.embeddingPrime (E.e.comp (algebraMap K AlgNumbers)) = w :=
  HeightOneSpectrum.ext (Ideal.ext fun z => (E.above z).symm)

theorem valuation_le_one_iff_norm_le_one3 (E : CoordinateRankEmbedding w) {a : K} : w.valuation K a ≤ 1 ↔ ‖E.e a‖ ≤ 1 := by
  have := ArithmeticAuxiliaries.valuation_le_one_iff_norm_le_one (E.e.comp (algebraMap K AlgNumbers)) (z := a)
  rwa [induced_place_eq] at this

theorem valuation_lt_one_iff_norm_lt_one (E : CoordinateRankEmbedding w) {a : K} : w.valuation K a < 1 ↔ ‖E.e a‖ < 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have h := valuation_le_one_iff_norm_le_one3 E (a := a⁻¹)
  have h1 : 0 < w.valuation K a := zero_lt_iff.2 ((map_ne_zero _).2 ha)
  have h2 : 0 < ‖E.e a‖ := by simpa using ha
  rw [map_inv₀, inv_le_one₀ h1, IntermediateField.coe_inv, map_inv₀, norm_inv, inv_le_one₀ h2] at h
  rw [← not_le, ← not_le, h]

end Hypotheses.PlaceValuationNormComparison
