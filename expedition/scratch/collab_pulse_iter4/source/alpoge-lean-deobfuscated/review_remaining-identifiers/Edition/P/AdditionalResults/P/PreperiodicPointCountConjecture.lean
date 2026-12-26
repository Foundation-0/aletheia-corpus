/- Reading edition
Defines when a projective point is preperiodic up to scaling under a homogeneous map, and
states a uniform bound on preperiodic points of size c·[K:ℚ]¹⁰⁸⁰ for degree at least two.
-/

import P.AdditionalResults.C.CanonicalHeightsOfBinaryMaps

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TwoEmbeddingInterpolation

def isPreperiodic3 {K : Type} [Field K] {de : ℕ} (f : HomogeneousMap2 K de) (x : Option K) : Prop :=
  ∃ m n : ℕ, m < n ∧ ∃ c : K, c ≠ 0 ∧
    f.act2^[n] (projCoords x) = c • f.act2^[m] (projCoords x)

def preperiodicCountBound (de : ℕ) : Prop :=
  2 ≤ de → SizeBoundOfManySmallPoints de →
    ∃ c : ℕ, 0 < c ∧
      ∀ (K : Type) [Field K] [NumberField K] (f : HomogeneousMap2 K de) (T : Finset (Option K)),
        (∀ x ∈ T, isPreperiodic3 f x) →
        (T.card : ℝ) ≤ (c : ℝ) * (Module.finrank ℚ K : ℝ) ^ (1080 : ℕ)

end TwoEmbeddingInterpolation
