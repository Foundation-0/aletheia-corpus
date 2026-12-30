import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.ModularLaw
import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.TransportStatement

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree
open AbcFoundations.WittJets (Normal Near homFiltration)

def ModulusReduceOf : Prop := ForAllRules fun ζ ξ κ => IsFrameRule ζ ξ κ → ∀ l, OneRowModulus ξ l → ModulusLaw ξ l

def LeafModulusOf : Prop := NearLimit → ForAllRules fun {p} _ _ _ {n} ζ ξ κ => IsFrameRule ζ ξ κ →
  ∀ κ₁ l, IsZeta ζ κ κ₁ l → ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z Z' : A → NameSampleSpace → ZMod (p ^ n)) (V : B → NameSampleSpace → ZMod (p ^ n)),
    Unif (fun ω α => Sum.elim Z V α ω) → Unif (fun ω α => Sum.elim Z' V α ω) →
    (∀ b, ∃ N, IsTorusLevel ζ ξ (Sum.elim Z V) (.inr b) N ∧ IsTorusLevel ζ ξ (Sum.elim Z' V) (.inr b) N) →
    ∀ (b : B) (k : A) (c : ℕ) (t : JetTheory.Kb p) (j : Fin n),
      dist (ξ (Sum.elim Z V) (leafRow b k c t) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) (leafRow b k c t) (Pi.single ((), j) 1)) ≤ 4 * l * √(JetTheory.H fun ω => Z k ω - Z' k ω)

def OneRowModulusOf : Prop := NearLimit → ElementaryWords → FrameCompletion → TransportOf → ModularLawOf → FreshMeanOf →
  LeafModulusOf → ForAllRules fun ζ ξ κ => IsFrameRule ζ ξ κ →
  ∀ κ₁ l, IsZeta ζ κ κ₁ l → OneRowModulus ξ l

end AbcNumberFields.DegreeFree.Continued.Frames
