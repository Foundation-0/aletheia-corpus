/- Reading edition
Given a transcendence basis with dual derivations, produces finitely many nonvanishing
parameter choices so every rational valuation ring admits a power series specialisation
with integral coordinates and a jet determinant lower bound.
-/

import P.AdditionalResults.P.PowerSeriesValuationData
import P.AdditionalResults.F.FiniteLogJacobianDerivativeBounds
import P.AdditionalResults.D.DerivationJacobianExpansions
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace SupportingContext.HeightAndValuationLemmas
open SupplementaryConditions MvPolynomial Module BoundContext
noncomputable section
variable {κ K : Type} [Field κ] [CharZero κ] [Field K] [Algebra κ K] {ν : ℕ} {y : Fin ν → K} {D : Fin ν → Derivation κ K K}

theorem exists_finset_log_jacobian_valuation_bound (hy : IsTranscendenceBasis κ y) (hD : ∀ a b, D a (y b) = if a = b then 1 else 0) (S₀ : Set K)
    (hS : S₀.Finite) (N j : ℕ) (hj : 0 < j) (x : Fin (ν + 1) → K) (hx : x = Fin.cons 1 y) : ∃ U : Finset (Fin ν → K),
    (∀ u ∈ U, logJacobianDet2 D u ≠ 0) ∧ ∀ O : ValuationSubring K, (∀ q : ℚ, (q : K) ∈ O) → ∀ c, (∀ a, x a / x c ∈ O) → ∃ u ∈ U,
      (∀ i, O.valuation (u i) = 1) ∧ ∃ T : K →+* PowerSeries2 ν K, (∀ a : κ, T (algebraMap κ K a) = MvPowerSeries.C (algebraMap κ K a)) ∧
        (∀ g, (T g).coeff 0 = g) ∧ (∀ a, Control O N (T (x a / x c)) 1) ∧ (∀ g ∈ S₀, g ∈ O → Control O N (T g) 1) ∧
        1 ≤ O.valuation (constantLinearCoeffMatrix fun a => T (x a / x c)).det ^ j * O.valuation (logJacobianDet2 D u * x c ^ (ν + 1)) ^ (j + 2 * ν) :=
  GenericEvaluationAux.exists_finset_log_jacobian_valuation_bound hy hD S₀ hS N j hj x hx

end
end SupportingContext.HeightAndValuationLemmas
