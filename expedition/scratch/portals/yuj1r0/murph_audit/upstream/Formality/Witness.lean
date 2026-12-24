import Formality.Expression
import Formality.Transfer

/-!
# An explicit derivation whose conclusion transfers but whose tree cannot

Both sites have the same syntax. The same evidence symbol denotes different
facts at the two sites. Meaning is compared across all four worlds, before
conditioning on the local premises. This prevents renaming the old premise.
-/
namespace Formality.Witness
open Expression
open Transfer

inductive Side where
  | first
  | second

abbrev F := Formula Atom
def evidence : F := .atom .evidence
def goal : F := .atom .goal

def meaning : Side → F → World → Prop
  | .first => left
  | .second => right

/-- Each site may use its own evidence and all local semantic consequences.
    Only the goal is licensed as a message. -/
def net : Network Side (fun _ => F) where
  input _ a := a = evidence
  rule i _ ps a := ∀ w, (∀ k, meaning i (ps k) w) → meaning i a w
  bridge _ _ a b := a = goal ∧ b = goal

def localTree (i : Side) : Derivation net i goal :=
  Derivation.infer (N := net) (i := i) (a := goal) (n := 1) (premises := fun _ => evidence)
    (by
      intro w hs
      cases i with
      | first => exact (shared_conclusion w).mpr (.inl (hs 0))
      | second => exact (shared_conclusion w).mpr (.inr (hs 0)))
    (fun _ => .input rfl)

def received : Derivation net .second goal :=
  Derivation.send (i := .first) (a := goal) ⟨rfl,rfl⟩ (localTree .first)

def represents (i : Side) (a b : F) : Prop :=
  ∀ w, right b w ↔ meaning i a w

def localProof (b : F) : Prop := ∀ w, B w → right b w

theorem goal_agrees : represents .first goal goal := fun _ => Iff.rfl

theorem local_alternative : localProof goal :=
  fun w h => (shared_conclusion w).mpr (.inr h)

/-- Even giving the receiver an arbitrary derivability relation cannot
    provide a faithful name for the first leaf. -/
theorem no_faithful_replay (P : F → Prop) (b : F) :
    ¬ Replay represents P received b := by
  intro plan
  cases plan with
  | send _ source _ =>
    cases source with
    | infer _ children _ =>
      have leaf := children 0
      have named := (replay leaf).1
      exact mutual_nonexpressibility.2 ⟨_,named⟩

theorem conclusion_without_replay :
    represents .first goal goal ∧ localProof goal ∧
      ¬ Replay represents localProof received goal :=
  ⟨goal_agrees, local_alternative, no_faithful_replay _ _⟩

end Formality.Witness
