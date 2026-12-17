/- Reading edition
Defines the statement that for bounded dimension, an embedding of domains admits a
polynomially bounded level q so that congruence subgroups of level Mq map into level 3M
congruence subgroups compatibly.
-/

import P.PureShimura.M.ModularFunctionBoundStatements

set_option autoImplicit false
namespace PureShimura2.ModularFunctionBounds
open W (isIrreducibleDatum AdmissibleExtension)
def LevelCongruenceCompatibility : Prop := ∀ n, ∃ c : ℕ, ∀ (D D' : Datum2) p (N : ℕ), D.n ≤ n → isIrreducibleDatum D → isIrreducibleDatum D' → AdmissibleExtension D' D p N N → |(killingMatrix2 D'.L ℤ).det| ≤ N →
  ∃ q, 0 < q ∧ q ≤ (N + 2) ^ c ∧ ∀ M, ∀ γ' ∈ D'.level2 (M * q), ∃ γ ∈ D.level2 (3 * M), SubdataAndModularForms.queryKey γ * p = p * SubdataAndModularForms.queryKey γ'
end PureShimura2.ModularFunctionBounds
