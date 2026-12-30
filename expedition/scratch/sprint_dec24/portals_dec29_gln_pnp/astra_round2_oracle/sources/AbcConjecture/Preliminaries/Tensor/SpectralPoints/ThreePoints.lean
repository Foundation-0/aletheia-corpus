module
public import AbcConjecture.Preliminaries.Tensor.SpectralPoints.OnePointExtension

@[expose] public section

namespace SpectralPoints
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y Z D : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype Z] [Fintype D] [Inhabited V] {φ : BundledTensor K V → ℝ} {u v w : V}

lemma cast_two (k : ℕ) : ((2 ^ k : ℕ) : ℝ) = 2 ^ (k : ℝ) := by simp

end SpectralPoints
