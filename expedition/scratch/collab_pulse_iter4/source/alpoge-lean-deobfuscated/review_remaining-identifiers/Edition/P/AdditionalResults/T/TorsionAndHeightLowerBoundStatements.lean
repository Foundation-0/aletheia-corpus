/- Reading edition
States a uniform bound c·[K:ℚ]¹⁰⁸⁰ on torsion points of elliptic curves and a uniform
lower bound on canonical heights of non-preperiodic points for homogeneous maps.
-/

import P.AdditionalResults.P.PreperiodicPointCountConjecture

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TwoEmbeddingInterpolation

def torsionCountBound : Prop :=
  SizeBoundOfManySmallPoints 4 → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K] (W : WeierstrassCurve K) [W.IsElliptic]
    (T : Finset W.toAffine.Point), (∀ P ∈ T, IsOfFinAddOrder P) → T.card ≤ c * Module.finrank ℚ K ^ 1080

def canonicalHeightLowerBound (de : ℕ) : Prop :=
  2 ≤ de → SizeBoundOfManySmallPoints de → ∃ c : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousMap2 K de) (x : Option K),
    ¬ isPreperiodic3 f x → size f / (de : ℝ) ^ (c * Module.finrank ℚ K ^ 1080) ≤ canonicalHeight4 f x

end TwoEmbeddingInterpolation
