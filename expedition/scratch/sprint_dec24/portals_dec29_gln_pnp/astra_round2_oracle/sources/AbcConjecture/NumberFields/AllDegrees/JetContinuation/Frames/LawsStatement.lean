import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.Defs

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree
open AbcFoundations.WittJets (Normal Near homFiltration)

def AddSmulOf : Prop := NearLimit → ForAllRules fun _ ξ _ => HasTransport ξ → AddLaw ξ ∧ SmulLaw ξ

def GramOf : Prop := NearLimit → ForAllRules fun _ ξ κ => HasTransport ξ → GramLaw ξ κ

def SubOf : Prop := NearLimit → ForAllRules fun _ ξ _ => HasTransport ξ → SubLaw ξ

def NormalOf : Prop := NearLimit → ForAllRules fun _ ξ _ => HasTransport ξ → NormalLaw ξ

def RowMoveOf : Prop := NearLimit → ForAllRules fun {p} _ _ _ {n} ζ ξ _ => HasTransport ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (M : Matrix σ σ (Witt p)) (a : σ × Fin n → ℝ≥0), IsUnit M.det →
    (∀ E : σ → NameSampleSpace → ZMod (p ^ n), Unif (fun ω α => E α ω) → ξ E M a = ζ E a) →
    ∀ {A : Type} [Fintype A] [DecidableEq A] (Z : A → NameSampleSpace → ZMod (p ^ n)) (w : Matrix σ A (Witt p)),
      Unif (fun ω α => Z α ω) → IsFrame w → ξ Z (M * w) a = ξ Z w a

def TeichUnitBaseOf : Prop := NearLimit → ForAllRules fun {p} _ _ _ {n} ζ ξ _ => HasTransport ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a (t : σ → (JetTheory.Kb p)ˣ),
    Unif (fun ω α => E α ω) → ξ E (Matrix.diagonal fun α => WittVector.teichmuller p (t α : JetTheory.Kb p)) a = ζ E a

def OneUnitBaseOf : Prop := NearLimit → ForAllRules fun {p} _ _ _ {n} ζ ξ _ => HasTransport ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a (u : σ → Witt p),
    Unif (fun ω α => E α ω) → (∀ α, (p : Witt p) ∣ u α - 1) → ξ E (Matrix.diagonal u) a = ζ E a

def UnitOf : Prop := NearLimit → RowMoveOf → TeichUnitBaseOf → OneUnitBaseOf →
  ForAllRules fun _ ξ _ => HasTransport ξ → UnitLaw ξ

def ShearBaseOf : Prop := NearLimit → ForAllRules fun {p} _ _ _ {n} ζ ξ _ => HasTransport ξ → UnitLaw ξ →
  ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) a (α γ : σ) (i : ℕ) (χ : Witt p), α ≠ γ →
    Unif (fun ω α => E α ω) → (∀ m, lev (fun j => a (α, j)) (m + i) ≤ lev (fun j => a (γ, j)) m) →
    ξ E ((1 : Matrix σ σ (Witt p)).updateRow α (Pi.single α (1 : Witt p) + ((p : Witt p) ^ i * χ) • (Pi.single γ (1 : Witt p) : σ → Witt p))) a = ζ E a

def ShearOf : Prop := NearLimit → RowMoveOf → ShearBaseOf → ForAllRules fun _ ξ _ => HasTransport ξ → UnitLaw ξ →
  ShearLaw ξ

end AbcNumberFields.DegreeFree.Continued.Frames
