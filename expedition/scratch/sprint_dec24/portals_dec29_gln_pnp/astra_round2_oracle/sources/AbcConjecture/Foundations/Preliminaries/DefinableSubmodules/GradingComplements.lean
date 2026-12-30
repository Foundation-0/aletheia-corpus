module

public import AbcConjecture.Foundations.Preliminaries.DefinableSubmodules.EndomorphismImages

@[expose] public section

noncomputable section
namespace AbcFoundations
universe u

namespace FiniteLengthSystem
variable {R : Type} [CommRing R] {M : FiniteLengthSystem.{u} R}

theorem isCompl_step {x x' : M.F} (h : Fil.Opp x x') {a : ℝ} (ha : x.law {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := by
  obtain ⟨e, he, h₁, h₂⟩ := exists_idem h a ha
  rw [← h₁, ← h₂]
  exact PP.Sub.isCompl_of_idem he

end FiniteLengthSystem
end AbcFoundations
