import AbcConjecture.NumberFields.AllDegrees.ContinuedJets

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Line
open AbcFoundations AbcFoundations.Heights HCone AbcFoundations.WittJets AbcNumberFields.DegreeFree
open AbcFoundations.JetTheory (Kb AA FinitaryGLZModPow eA)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : FiniteLengthSystem.{0} (Kb p)} {κ : ℝ} {X : ExactModuleSystem m Ω κ}

def GoodLine (O : OrbitPoints X) (v : WittVec p) (j : ℕ) (y : Ω.F) : Prop :=
  X.Over {N | LivesOffFrameVector 1 0 N} y ∧
    (y ⊞₂ X.ζ (ln (eA 0) (m + 1 - j))) ⊞₂ X.ζ (sp (eA 0)) = O.pt ((p : Witt p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (sp (eA 0))

def IsSwap (g : FinitaryGLZModPow p m) (i : ℕ) : Prop := ∀ l, g.1 (eA l) = eA (Equiv.swap 0 i l)

end AbcNumberFields.DegreeFree.Continued.Line
