/- Reading edition
Defines the statement that an embedding of domains admits a holomorphic factor whose
powers pull back automorphic forms of compatible levels to forms on the smaller domain,
preserving coordinate rank embeddings.
-/

import P.PureShimura.M.ModularFunctionBoundStatements

set_option autoImplicit false
namespace PureShimura2.ModularFunctionBounds
open W (isIrreducibleDatum AdmissibleExtension reindexRat CoordinateRankEmbedding Int)
def PullbackFormTransfer : Prop := ∀ (D D' : Datum2) p (N X : ℕ), isIrreducibleDatum D → isIrreducibleDatum D' → AdmissibleExtension D' D p N X → ∃ j : Vec2 D'.n ℝ → ℂ, D'.IsHolomorphicAtIdentity j ∧
  (∀ M M' w f, 3 ∣ M → (∀ γ' ∈ D'.level2 M', ∃ γ ∈ D.level2 M, SubdataAndModularForms.queryKey γ * p = p * SubdataAndModularForms.queryKey γ') → D.IsAutomorphicForm M w f →
    D'.IsAutomorphicForm M' (D.n / D'.n * w) fun y => j y ^ w * f (reindexRat p y)) ∧ ∀ M w r (z : Vec2 D.n ℝ → Fin r → ℂ) Δ M' k f, CoordinateRankEmbedding D M w z Δ →
      0 < M' → D'.IsAutomorphicForm M' (D.n / D'.n * w * k) f → Int D'.X Set.univ k f fun y => j y ^ w • z (reindexRat p y)
end PureShimura2.ModularFunctionBounds
