module

public import AbcConjecture.Foundations.Models.LiouvilleClasses

@[expose] public section

noncomputable section
namespace AbcFoundations.Tiling
variable {V : Type} [Fintype V]

def dirForm (θ : ℝ) (p : E2) : ℝ := p 0 * Real.cos θ + p 1 * Real.sin θ

def supp (K : Set E2) (θ : ℝ) : ℝ := sSup (dirForm θ '' K)

def HalfPerimeter (K : Set E2) : ℝ := (∫ θ in (0 : ℝ)..2 * Real.pi, supp K θ) / 2

def Vup (y : V → E2) : ℝ := (∫ θ in (0 : ℝ)..Real.pi, supp (Set.range y) θ) / 2

def LowerHalfIntrinsicVolume (y : V → E2) : ℝ := (∫ θ in Real.pi..2 * Real.pi, supp (Set.range y) θ) / 2

end AbcFoundations.Tiling
