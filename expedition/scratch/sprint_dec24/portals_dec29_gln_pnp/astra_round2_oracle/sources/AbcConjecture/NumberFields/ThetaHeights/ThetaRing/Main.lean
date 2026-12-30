module
public import AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Finite
public import AbcConjecture.NumberFields.ThetaHeights.ThetaRing.BoundedIntegral.Descent
public import AbcConjecture.NumberFields.ThetaHeights.Level.GoodLevel

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

theorem modularFactsAt_of_levelGood {g M : ℕ} {c : ℝ} (hL : LevelGood g c M) : ModularFactsAt g M :=
  ⟨modularFinite_of_levelGood hL, modularTranscendence_of_levelGood hL, modularGraded g M,
    modularBoundedIntegral_of_levelGood hL, modularRational hL.pos⟩

theorem modularFacts_of (h : ExactReduction) : ModularFacts := by
  intro g
  obtain ⟨c, M₀, hM₀⟩ := exists_levelGood h g
  exact ⟨M₀, fun M hM hle h4 => modularFactsAt_of_levelGood (hM₀ M hle hM h4)⟩

end AbcNumberFields.ThetaHeights
