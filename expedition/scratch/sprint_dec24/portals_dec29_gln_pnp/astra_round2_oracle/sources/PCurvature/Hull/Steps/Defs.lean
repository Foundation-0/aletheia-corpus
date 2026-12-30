import PCurvature.Hull.Steps.Linear
import GaussianModel.RankTwo.Planes.Matrices.Main
import GaussianModel.Foundations.CurveSquare.Smoothing.Basic
namespace PCurvatureTheory.Hull.Steps
open GaussianFoundations GaussianFoundations.Rules Maass RankTwoForms.Planes Filter
open GaussianFoundations.Motives (Qbar)

variable {F : Type} [Field F] [NumberField F] {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {Q : Width τ} {ι ι' : τ → Type} {κ κ' : Type}
  [Finite κ] [Finite κ']

noncomputable abbrev graphStep (f : L.Map κ κ') (a : ℝ) : L.Sub κ := (peak f.graph a).map .fst

def Whole (G : ∀ i, Matrix (ι' i) (ι i) F) : Prop := ∃ C : ℝ, ∀ᶠ i in τ.𝒰, ∀ u, Low (Real.exp (C * τ.N i)) (G i u)

def Spans [∀ i, Fintype (ι i)] (Φ : Frame W Q) (e : F →+* Qbar) (A : Space Q ι κ) (Z : ∀ i, Submodule F (ι i → F)) (X : L.Sub κ) : Prop :=
  ∃ G : ∀ i, Matrix (ι i) (ι i) F, Whole G ∧ (∀ᶠ i in τ.𝒰, LinearMap.range (G i).mulVecLin = Z i) ∧ (Φ.op A A fun i => (G i).map e).range = X

end PCurvatureTheory.Hull.Steps
