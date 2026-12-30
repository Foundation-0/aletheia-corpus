module

public import AbcConjecture.Foundations.HadamardValuedLattices.ValuedLatticeLemmas

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
universe u

@[ext] structure Fil (L : Type*) [RkLat L] where
  step : ℝ → L
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  sqPos : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  sqNeg : IntegrableOn (fun a => a * (mass L - val (step a))) (Set.Iio 0)

structure IsFil {L : Type*} [RkLat L] (step : ℝ → L) : Prop where
  anti : Antitone step
  left : ∀ a, step a = ⨅ b ∈ Set.Iio a, step b
  top : ⨆ a, step a = ⊤
  bot : ⨅ a, step a = ⊥
  sqPos : IntegrableOn (fun a => a * val (step a)) (Set.Ioi 0)
  sqNeg : IntegrableOn (fun a => a * (mass L - val (step a))) (Set.Iio 0)

namespace Fil
variable {L : Type*} [RkLat L]
@[reducible] def of (s : ℝ → L) (h : IsFil s) : Fil L := ⟨s, h.anti, h.left, h.top, h.bot, h.sqPos, h.sqNeg⟩
theorem isFil (x : Fil L) : IsFil x.step := ⟨x.anti, x.left, x.top, x.bot, x.sqPos, x.sqNeg⟩
def ell (x y : Fil L) (r : ℝ) : ℝ := ∫ a, ValLat.rel (x.step a) (y.step (a - r))
def filtrationDist (x y : Fil L) : ℝ := √(2 * ∫ r in Set.Ioi (0:ℝ), (ell x y r + ell y x r))
end Fil

end AbcFoundations
