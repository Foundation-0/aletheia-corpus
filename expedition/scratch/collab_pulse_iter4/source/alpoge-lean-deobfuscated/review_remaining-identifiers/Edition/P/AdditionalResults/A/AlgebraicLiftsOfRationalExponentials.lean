/- Reading edition
Chooses algebraic numbers indexed by rationals whose images under a given complex
embedding equal the corresponding exponential values.
-/

import P.AdditionalResults.C.ComputableFunctionAndPredicateRules
import P.AdditionalResults.E.EtaleIdentityChartsAndDimension
import P.AdditionalResults.C.ComplexAlgebraicElementsInEmbeddingRange
import P.AdditionalResults.A.AlgebraicityOfThetaTorsionValues

set_option linter.unusedSectionVars false
open Module Matrix Transcendence.K AbelianVarietyArithmetic
noncomputable section
namespace diagonalEqualizer.K

theorem exists_rational_exponential_lift (e : AlgNumbers →+* ℂ) : ∃ E : ℚ → AlgNumbers, ∀ t, e (E t) = ex t := by
  choose E hE using fun t : ℚ => exists_preimage_of_algebraic e (PiIExponential.isAlgebraic_ex_rat t)
  exact ⟨E, hE⟩

end diagonalEqualizer.K

end
