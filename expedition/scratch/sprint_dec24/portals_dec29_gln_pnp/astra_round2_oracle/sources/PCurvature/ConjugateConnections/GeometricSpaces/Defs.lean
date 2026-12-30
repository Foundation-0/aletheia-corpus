import PCurvature.ConjugateConnections.Defs

noncomputable section
namespace PCurvatureTheory.Conjugate
open Polynomial Matrix Filter Topology Real
open scoped PowerSeries

variable {F ι : Type} [Field F] [Fintype ι]

def solutions (Y : Matrix ι ι F⟦X⟧) (N W : ℕ) : Submodule F (Unit × Fin W → F) :=
  .span F {v | ∃ h : Matrix ι ι F[X], (∀ i j, (h i j).degree < N) ∧ ∀ k, v k = PowerSeries.coeff k.2 (pair h Y)}

end PCurvatureTheory.Conjugate
