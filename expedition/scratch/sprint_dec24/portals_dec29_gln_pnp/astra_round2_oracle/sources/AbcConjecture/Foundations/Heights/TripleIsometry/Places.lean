module

public import AbcConjecture.Foundations.Heights.LimitSpace.RealShear
public import AbcConjecture.Foundations.Heights.TripleIsometry.Variables

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights.TripleIsometry
open Regime
variable {R : Regime} {a b c : ℕ → ℕ}

variable {r : ℕ} {𝔭 𝔮 : LimitPlaceIndex} {u v w : ℕ → ℕ}

theorem mult_le (h𝔭 : 𝔭.IsAdmissiblePlace R) : ∀ᶠ i in (R.U : Filter ℕ), (𝔭.mult i : ℝ) ≤ 𝔭.u i := by
  filter_upwards [h𝔭.1] with i hu
  cases 𝔭 with
  | fin u => simp [LimitPlaceIndex.mult, LimitPlaceIndex.u]
  | inf u => simpa [LimitPlaceIndex.mult] using one_le_two.trans hu

variable (W : LimitHeightInequalities R a b c)

end AbcFoundations.Heights.TripleIsometry
