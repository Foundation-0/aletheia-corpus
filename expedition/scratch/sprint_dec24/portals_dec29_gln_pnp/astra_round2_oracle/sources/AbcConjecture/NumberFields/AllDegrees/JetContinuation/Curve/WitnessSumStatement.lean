import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Curve.CurveLawStatement

open scoped NNReal
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Curve
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree

def WitnessBoxAt : Prop := ∀ (p : ℕ) [Fact p.Prime] [NeZero p] (W : JetTheory.ResData p) (n : ℕ) (ξ : CombOver W n) (κ : ℝ) (ζ : Comb W n),
  IsFrameRule ζ ξ κ → ∀ {A σ B : Type} [Fintype A] [DecidableEq A] [Fintype σ] [DecidableEq σ] [Fintype B]
    (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)) (top bot : B → σ) (k : ℕ) (N : Fin k → ℤ) (s : Witt p)
    (a b₁ b₂ : σ × Fin n → ℝ≥0) (c₁ c₂ : HarderNarasimhan.CurveFiltration (HarderNarasimhan.Lev.frob (JetTheory.Kb p) p) W.M),
    Unif (fun ω α => Z α ω) → IsFrame w → Function.Injective (Sum.elim top bot) →
    Function.Injective (fun v => (N v : ZMod p)) →
    IsWitness ξ κ Z w top bot N s a b₁ c₁ → IsWitness ξ κ Z w top bot N s a b₂ c₂ →
    IsWitness ξ κ Z w top bot N s a (b₁ + b₂) (c₁ ⊞₂ c₂)

def CurveLawOfDistinctNodes : Prop := CurveLabelLip → CurveFromWitness → WitnessBoxAt → WitnessConst → PlaneWitness →
  PlaneCurveOf → Continued.OrbitCongrAll → CurveLawOf

end AbcNumberFields.DegreeFree.Continued.Curve
