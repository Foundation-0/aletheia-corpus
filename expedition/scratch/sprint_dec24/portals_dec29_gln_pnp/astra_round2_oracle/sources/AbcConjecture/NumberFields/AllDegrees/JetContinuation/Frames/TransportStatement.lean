import AbcConjecture.NumberFields.AllDegrees.JetContinuation.Frames.Defs

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.DegreeFree.Continued.Frames
open AbcFoundations AbcFoundations.Heights HCone AbcNumberFields.DegreeFree
open AbcFoundations.WittJets (Normal Near homFiltration)

def MovesMulOf : Prop := ForAllRules fun _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B],
  Moves ξ (1 : Matrix B B (Witt _)) ∧ ∀ g h : Matrix B B (Witt _), Moves ξ g → Moves ξ h → Moves ξ (g * h)

def MovesCongrOf : Prop := ForAllRules fun {p} _ _ {_} {n} _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (g h : Matrix B B (Witt p)), (∀ a b, (p : Witt p) ^ n ∣ g a b - h a b) → Moves ξ g → Moves ξ h

def MovesTransvectionOf : Prop := ForAllRules fun {p} _ _ _ _ _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a b : B) (c : ℤ), a ≠ b → Moves ξ (Matrix.transvection a b (c : Witt p))

def MovesScalingOf : Prop := ForAllRules fun {p} _ _ _ _ _ ξ _ => ∀ {B : Type} [Fintype B] [DecidableEq B]
  (a : B) (t : (JetTheory.Kb p)ˣ), Moves ξ (Matrix.diagonal (Function.update 1 a (WittVector.teichmuller p (t : JetTheory.Kb p))))

def TransportOfMoves : Prop := FrameCompletion → ForAllRules fun {p} _ _ _ _ _ ξ _ =>
  (∀ {B : Type} [Fintype B] [DecidableEq B] (g : Matrix B B (Witt p)), g.det = 1 → Moves ξ g) → HasTransport ξ

end AbcNumberFields.DegreeFree.Continued.Frames
