import PCurvature.Hull.Complex.Main

noncomputable section
namespace PCurvatureTheory.Hull.Infinity
open GaussianFoundations GaussianVarieties Setting Ground NumberField
variable [Ground] {ι κ μ F : Type} [Finite ι] [Finite κ] [Finite μ] [Field F] [NumberField F] (e : F →+* Qbar) (w : InfinitePlace F)

def Deep (s θ : ℝ) (A : L.Map ι κ) (T : L.Map ι μ) (X : L.Sub κ) : Prop :=
  ∃ (B : L.Map ι κ) (C : L.Map μ κ), meanRk e w s B ≤ θ ∧ meanRk e w s C ≤ θ ∧ ∀ x, A x - B x - C (T x) ∈ X

end PCurvatureTheory.Hull.Infinity
