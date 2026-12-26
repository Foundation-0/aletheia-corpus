/-!
# Relative strength of the robust conjecture

This module checks the implications of explicit hypotheses about an object
calculus. Lean's propositions describe derivability and truth externally.
Sentences of the object calculus, including consistency statements, are data.

The arithmetization, the complexity lower bound, the representation of totality
and the second incompleteness theorem are inputs to this argument.
-/

namespace Formality.Strength

/-- Rules of the object calculus used below. The operation 'add' extends a
theory by one sentence. The operation 'con' forms a sentence inside the calculus. -/
structure Calculus (Sentence Theory : Type) where
  proves : Theory → Sentence → Prop
  imp : Sentence → Sentence → Sentence
  bot : Sentence
  con : Theory → Sentence
  add : Theory → Sentence → Theory
  mp : ∀ {t : Theory} {a b : Sentence}, proves t (imp a b) → proves t a → proves t b
  weaken : ∀ {t : Theory} {a b : Sentence}, proves t a → proves (add t b) a
  added : ∀ (t : Theory) (a : Sentence), proves (add t a) a
  discharge : ∀ {t : Theory} {a b : Sentence}, proves (add t a) b → proves t (imp a b)
  explode : ∀ {t : Theory} {a : Sentence}, proves t bot → proves t a

variable {S T : Type}

/-- External consistency of a theory. -/
def Consistent (C : Calculus S T) (t : T) : Prop := ¬ C.proves t C.bot

/-- The required form of Gödel's second theorem only concerns extensions
of B by a single sentence. It is never applied to the full truth extension. -/
def Second (C : Calculus S T) (B : T) : Prop :=
  ∀ a : S, Consistent C (C.add B a) → ¬ C.proves (C.add B a) (C.con (C.add B a))

/-- The robust sentence Ω, the core sentences Ψ, and the totality sentences.
The final rule expresses the effect on consistency of translating a proof
with extra assumption b into one with extra assumption a. -/
structure Scheme (C : Calculus S T) (B : T) where
  robust : S
  core : T → S
  total : Nat → S
  baseClause : C.proves B (C.imp robust (core B))
  specializeAt : ∀ e : Nat,
    C.proves B (C.imp robust (C.imp (total e) (core (C.add B (total e)))))
  gapConsistency : ∀ e : Nat,
    C.proves B (C.imp (core (C.add B (total e))) (C.con (C.add B (total e))))
  transfer : ∀ {a b : S}, C.proves B (C.imp a b) →
    C.proves B (C.imp (C.con (C.add B a)) (C.con (C.add B b)))

variable {C : Calculus S T} {B : T} (W : Scheme C B)

/-- B proves both directions of the equivalence between η and totality
of a particular program. -/
def Represents (η : S) : Prop :=
  ∃ e : Nat, C.proves B (C.imp η (W.total e)) ∧ C.proves B (C.imp (W.total e) η)

/-- The consistency consequence is conditional on η inside the object
calculus. The proof needs no assumption that η is true. -/
theorem consistencyFor {η : S} (h : Represents W η) :
    C.proves B (C.imp W.robust (C.imp η (C.con (C.add B η)))) := by
  cases h with
  | intro e he =>
    apply C.discharge
    apply C.discharge
    have liftB : ∀ {a : S}, C.proves B a → C.proves (C.add (C.add B W.robust) η) a := by
      intro a p
      exact C.weaken (C.weaken p)
    have hΩ : C.proves (C.add (C.add B W.robust) η) W.robust :=
      C.weaken (C.added B W.robust)
    have hη := C.added (C.add B W.robust) η
    have ht := C.mp (liftB he.1) hη
    have hc := C.mp (C.mp (liftB (W.specializeAt e)) hΩ) ht
    exact C.mp (liftB (W.transfer he.2)) (C.mp (liftB (W.gapConsistency e)) hc)

/-- No consistent extension by a represented sentence can prove Ω. -/
theorem noExtensionProof {η : S} (h : Represents W η) (h2 : Second C B)
    (hc : Consistent C (C.add B η)) : ¬ C.proves (C.add B η) W.robust := by
  intro hΩ
  exact h2 η hc (C.mp (C.mp (C.weaken (consistencyFor W h)) hΩ) (C.added B η))

/-- For the paper's comparison, θ is the sentence P ≠ NP. The implication
from Ψ to θ and the representation of θ are separate inputs. -/
theorem strictComparison {θ : S} (hGap : C.proves B (C.imp (W.core B) θ))
    (hθ : Represents W θ) (h2 : Second C B) (hc : Consistent C (C.add B θ)) :
    C.proves B (C.imp W.robust θ) ∧
    C.proves B (C.imp W.robust (C.con (C.add B θ))) ∧
    ¬ C.proves B (C.imp θ W.robust) := by
  have forward : C.proves B (C.imp W.robust θ) := by
    apply C.discharge
    exact C.mp (C.weaken hGap) (C.mp (C.weaken W.baseClause) (C.added B W.robust))
  refine ⟨forward, ?_, ?_⟩
  · apply C.discharge
    have hΩ := C.added B W.robust
    exact C.mp (C.mp (C.weaken (consistencyFor W hθ)) hΩ) (C.mp (C.weaken forward) hΩ)
  · intro back
    exact noExtensionProof W hθ h2 hc (C.mp (C.weaken back) (C.added B θ))

/-- An upper theory can have many additional sentences. A finite proof
uses only finitely many, represented here by a single allowed conjunction η.
For the application, 'allowed' selects true Π₂ sentences. -/
theorem noUniversalProof (star : T) (allowed : S → Prop)
    (hSupport : ∀ a : S, C.proves star a →
      ∃ η : S, allowed η ∧ C.proves (C.add B η) a)
    (hEncode : ∀ η : S, allowed η → Represents W η)
    (hSound : ∀ η : S, allowed η → Consistent C (C.add B η))
    (h2 : Second C B) : ¬ C.proves star W.robust := by
  intro hΩ
  cases hSupport W.robust hΩ with
  | intro η hη =>
    exact noExtensionProof W (hEncode η hη.1) h2 (hSound η hη.1) hη.2

/-- If the semantic clauses of Ω hold, each standard clause has a proof
in the truth extension. The inputs describe access to true core sentences
and to a refutation of totality whenever a program has a divergent input.
The quantifier over programs in the conclusion is external. -/
theorem everyInstance (star : T) (trueInN : S → Prop)
    (hBase : trueInN (W.core B))
    (hTrue : ∀ e : Nat, trueInN (W.total e) → trueInN (W.core (C.add B (W.total e))))
    (hCore : ∀ t : T, (t = B ∨ ∃ e : Nat, t = C.add B (W.total e)) →
      trueInN (W.core t) → C.proves star (W.core t))
    (hCases : ∀ e : Nat, trueInN (W.total e) ∨ C.proves star (C.imp (W.total e) C.bot)) :
    C.proves star (W.core B) ∧
    ∀ e : Nat, C.proves star (C.imp (W.total e) (W.core (C.add B (W.total e)))) := by
  refine ⟨hCore B (Or.inl rfl) hBase, ?_⟩
  intro e
  apply C.discharge
  cases hCases e with
  | inl ht => exact C.weaken (hCore _ (Or.inr ⟨e, rfl⟩) (hTrue e ht))
  | inr hn => exact C.explode (C.mp (C.weaken hn) (C.added star (W.total e)))

end Formality.Strength
