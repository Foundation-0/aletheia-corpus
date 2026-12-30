import PCurvature.Hull.Unit.World.Near
import PCurvature.Hull.Unit.World.Carry

namespace PCurvatureTheory.Hull.AnyUnit
open GaussianFoundations GaussianFoundations.Motives Maass

theorem exists_world [AnyUnit] : ∃ (L : Lin) (_ : World L) (_ : AllFields scale L), (Neutral : Class L).HasSwaps ∧ HasReadings L ∧
    HardSubspace₂.Separating (Neutral : Class L) ∧ ∃ (B : GaussianFoundations.Statement.BitPermutationGraphs L) (C : ℝ), ∀ ξ, TestsBoundedBy.HasKurtosisBound C (B.q ξ) :=
  AnyWorld.SeparatingWorlds.out

end PCurvatureTheory.Hull.AnyUnit
