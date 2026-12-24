/- Reading edition
Proves that for a rank distance within bounds, the associated congruence level sequence is
eventually at most the underlying integer sequence u.
-/

module
public import P.Auxiliary.F.ForwardStepForAllRanks
public import P.Auxiliary.L.LogOverJLimits

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AuxiliaryTheory.GrowthScaleModels.ScaleAsymptotics
open GrowthScale
variable {R : GrowthScale} {a b c : ℕ → ℕ}

variable {r : ℕ} {𝔭 𝔮 : Place2} {u v w : ℕ → ℕ}

theorem eventually_le_modulus (hWithinBounds3 : 𝔭.withinBounds R) : ∀ᶠ i in (R.U : Filter ℕ), (𝔭.convolveMatrix i : ℝ) ≤ 𝔭.u i := by
  refine hWithinBounds3.1.mono fun i h2 => ?_
  rcases 𝔭 with u | u
  · simp [Place2.convolveMatrix, Place2.u, constantLift]
  · have : (2 : ℝ) ≤ u i := by exact_mod_cast h2
    simp only [Place2.convolveMatrix, Place2.u, Pi.one_apply, Int.cast_one]
    linarith

variable (W : HeightEstimateModel R a b c)

end AuxiliaryTheory.GrowthScaleModels.ScaleAsymptotics
