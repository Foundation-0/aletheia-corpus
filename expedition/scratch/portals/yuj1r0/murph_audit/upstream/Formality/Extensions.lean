import Formality.Expression
import Formality.Records

/-!
# Expressibility under admissible extensions

A rule takes a family of available presentations as inputs and licenses a new
presentation. The starting family and the rules are parameters. To instantiate
the results one must specify both independently of the predicate under study.
The closure concerns available interpretations. Its members need not share
premises or form a consistent union of theories.
-/

namespace Formality.Extensions

open Formality.Expression

universe u v w z
variable {I : Type u} {L : I → Type v} {W : Type w}

/-- Every licensed output whose inputs belong to C also belongs to C. -/
def Closed (R : (I → Prop) → I → Prop) (C : I → Prop) : Prop :=
  ∀ (inputs : I → Prop) (i : I), R inputs i → (∀ j, inputs j → C j) → C i

/-- Intersection of all closed families containing the starting family. -/
def Reach (C₀ : I → Prop) (R : (I → Prop) → I → Prop) (i : I) : Prop :=
  ∀ C : I → Prop, (∀ j, C₀ j → C j) → Closed R C → C i

variable {C₀ : I → Prop} {R : (I → Prop) → I → Prop} {i : I}

theorem reach_base (h : C₀ i) : Reach C₀ R i :=
  fun _ contains _ => contains i h

theorem reach_closed : Closed R (Reach C₀ R) := by
  intro inputs i step available C contains closed
  exact closed inputs i step (fun j hj => available j hj C contains closed)

theorem reach_least {C : I → Prop} (contains : ∀ j, C₀ j → C j)
    (closed : Closed R C) (available : Reach C₀ R i) : C i :=
  available C contains closed

/-- A single sentence of one reachable presentation must agree with P
across the entire space of worlds. -/
def ExpressibleIn (C₀ : I → Prop) (R : (I → Prop) → I → Prop)
    (sem : (i : I) → L i → W → Prop) (P : W → Prop) : Prop :=
  ∃ i, Reach C₀ R i ∧ Expressible (sem i) P

variable {sem : (i : I) → L i → W → Prop} {x y : W}

/-- Agreement propagates through all admissible extensions if every
construction preserves agreement on this pair. -/
theorem indistinguishable_reach
    (base : ∀ j, C₀ j → Indistinguishable (sem j) x y)
    (step : Closed R (fun j => Indistinguishable (sem j) x y))
    (available : Reach C₀ R i) : Indistinguishable (sem i) x y :=
  reach_least (C := fun j => Indistinguishable (sem j) x y) base step available

/-- One pair of worlds suffices to rule out all the reachable presentations. -/
theorem not_expressible_in {P : W → Prop}
    (base : ∀ j, C₀ j → Indistinguishable (sem j) x y)
    (step : Closed R (fun j => Indistinguishable (sem j) x y))
    (diff : ¬ (P x ↔ P y)) : ¬ ExpressibleIn C₀ R sem P := by
  rintro ⟨i, hi, he⟩
  exact diff (invariant he (indistinguishable_reach base step hi))

/-- A faithful interpretation in one reachable language suffices for
expressibility of every sentence of the source, even without a computable
translation or a rule transferring derivations. -/
theorem expressible_of_interpretation {F : Type z} {source : F → W → Prop}
    (available : Reach C₀ R i) (faithful : ∀ a, Expressible (sem i) (source a))
    (a : F) : ExpressibleIn C₀ R sem (source a) :=
  ⟨i, available, faithful a⟩

/-- If the starting presentations and extension rules respect a view,
every expressible meaning factors through it. The recovering predicate
need not itself be definable in a reachable language. -/
theorem factors_of_expressible {X : Type z} (view : W → X) {P : W → Prop}
    (base : ∀ x y, view x = view y → ∀ j, C₀ j → Indistinguishable (sem j) x y)
    (step : ∀ x y, view x = view y →
      Closed R (fun j => Indistinguishable (sem j) x y))
    (expressed : ExpressibleIn C₀ R sem P) :
    ∃ f : X → Prop, ∀ w, f (view w) ↔ P w := by
  obtain ⟨i, hi, he⟩ := expressed
  apply (Records.recovery_iff view P).mpr
  intro x y same
  exact invariant he (indistinguishable_reach (base x y same) (step x y same) hi)

end Formality.Extensions
