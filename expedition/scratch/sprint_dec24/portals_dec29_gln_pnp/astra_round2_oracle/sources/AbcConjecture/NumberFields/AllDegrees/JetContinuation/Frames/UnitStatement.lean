import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.LawsStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree

def TeichShearBaseOf : Prop := NearLimit → RowMoveOf → TeichUnitBaseOf → ForAllRules fun {p} _ _ _ {n} ζ ξ _ =>
  HasTransport ξ → ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a (α γ : σ) (i : ℕ)
    (t : JetTheory.Kb p), α ≠ γ → Unif (fun ω α => E α ω) → (∀ m, lev (fun j => a (α, j)) (m + i) ≤ lev (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (Witt p)).updateRow α
      (Pi.single α (1 : Witt p) + ((p : Witt p) ^ i * WittVector.teichmuller p t) • (Pi.single γ (1 : Witt p) : σ → Witt p)))
      a = ζ E a

def OneUnitBaseFrom : Prop := NearLimit → AddSmulOf → SubOf → GramOf → RowMoveOf → TeichUnitBaseOf → TeichShearBaseOf →
  ForAllRules fun {p} _ _ _ {n} ζ ξ _ => HasTransport ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a (u : σ → Witt p),
    Unif (fun ω α => E α ω) → (∀ α, (p : Witt p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

end AbcNumberFields.DegreeFree.Continued.Frames
