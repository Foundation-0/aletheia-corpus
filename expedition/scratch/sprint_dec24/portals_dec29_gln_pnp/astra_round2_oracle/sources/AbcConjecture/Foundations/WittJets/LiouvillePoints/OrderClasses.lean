module

public import AbcConjecture.Foundations.Heights.LimitSpace.RealShear

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace AbcFoundations.Heights

def sing {n : ℕ} (o : Fin n) (t : ℝ≥0) (j : Fin n) : ℝ≥0 := if j = o then t else 0

def orderClassWeight {n : ℕ} (o : Fin n) (i : ℕ) (j : Fin n) : ℝ≥0 := if j = o then i else if j < o then 1 else 0

def ordWt {σ : Type} {n : ℕ} (o : σ → Fin n) (t : σ → ℝ≥0) (p : σ × Fin n) : ℝ≥0 := sing (o p.1) (t p.1) p.2

namespace Regime
variable (R : Regime)

def Small (Y : IntVariableSeq) : Prop := ∀ ε > 0, R.Below Y fun i => Real.exp (ε * R.J i)

end Regime

namespace LimData
variable {R : Regime} (W : LimData R)

def ζo (o : Fin R.n) (t : ℝ≥0) (Z : IntVariableSeq) : W.X := W.K (fun _ : Unit => Z) fun p => sing o t p.2

def Scale : Prop := ∀ (u u' : ℕ → ℕ) (ξ ξ' : ℝ≥0) (x z : W.X), (LimitPlaceIndex.inf u).IsAdmissiblePlace R → (LimitPlaceIndex.inf u').IsAdmissiblePlace R →
  ξ * (LimitPlaceIndex.inf u).depth R = ξ' * (LimitPlaceIndex.inf u').depth R →
  (LimitPlaceIndex.inf u).depth R * W.auxiliaryFunction₃ _ x (W.ν (.inf u) (ξ • z)) = (LimitPlaceIndex.inf u').depth R * W.auxiliaryFunction₃ _ x (W.ν (.inf u') (ξ' • z))

def Top (𝔭 : LimitPlaceIndex) (w : W.X) : Prop := ∀ x, W.auxiliaryFunction₃ 𝔭 x (W.ν 𝔭 w) ≤ W.D x

def Ray (𝔭 : LimitPlaceIndex) (w Θ : W.X) : Prop := ∀ x, W.auxiliaryFunction₃ 𝔭 x (W.ν 𝔭 w) + ip x Θ ≤ W.auxiliaryFunction₃ 𝔭 x (W.ν 𝔭 (w ⊞ Θ))

end LimData
end AbcFoundations.Heights
