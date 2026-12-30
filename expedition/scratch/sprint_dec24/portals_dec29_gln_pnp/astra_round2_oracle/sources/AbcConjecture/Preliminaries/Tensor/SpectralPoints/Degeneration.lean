module
public import AbcConjecture.Preliminaries.Tensor.SpectralPoints.ThreePoints
public import AbcConjecture.Preliminaries.Tensor.SpectralPoints.Defs
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.MeanInequalities

@[expose] public section

namespace SpectralPoints
open Finset
set_option linter.unusedSectionVars false

variable {K V X Y ι : Type} [Field K] [Fintype V] [DecidableEq V] [Fintype X] [Fintype Y]
  [Fintype ι] [Inhabited V] {φ : BundledTensor K V → ℝ} {u v w : V}

lemma ind_neg {p : Prop} (h : ¬ p) : (ind p : K) = 0 := by simp [h]

variable [DecidableEq ι]

end SpectralPoints
