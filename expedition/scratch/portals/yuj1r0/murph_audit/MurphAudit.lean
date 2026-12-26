import Formality
/-!
# Audit: `Formality.Length.MurphConjecture` is a schema, not Ψ_B

`MurphConjecture (F : Presentation)` quantifies over the indices of an
arbitrary record `F`. Nothing ties `F.program` to polynomial-time checkers,
`F.pair` to the theories V_i, `F.relay` to J_{T,Q}, or `F.checkU` to proofs
in U_{T,Q}. We exhibit three records:

* `FTrue`  : `MurphConjecture FTrue` holds with a *sound* checker present.
* `FFalse` : `Laws FFalse` holds and `¬ MurphConjecture FFalse`.
* `FVac`   : `Laws FVac` holds and `MurphConjecture FVac` holds vacuously.

So neither `MurphConjecture F` nor its negation follows from `Laws F`;
a Lean "refutation" or "proof" says nothing about the TeX sentence Ψ_B.
-/
open Formality.Length

namespace MurphAudit

/-- ¬(x₀ ∧ ¬x₀), a tautology. -/
def T0 : Formula := .neg (.conj (.var 0) (.neg (.var 0)))

theorem taut_T0 : Taut T0 := by
  intro v
  cases h : v 0 <;> simp [T0, Formula.eval, h]

theorem not_taut_var0 : ¬ Taut (.var 0) := by
  intro h
  have := h (fun _ => false)
  simp [Formula.eval] at this

def acceptAll : Verifier := fun _ _ => true
def rejectAll : Verifier := fun _ _ => false

theorem sound_rejectAll : Sound rejectAll := by
  intro A p h; simp [rejectAll] at h

theorem not_sound_acceptAll : ¬ Sound acceptAll :=
  fun h => not_taut_var0 (h (.var 0) [] rfl)

/-- Every circuit "compiles" to the fixed tautology T0; R and Y accept all. -/
def relayAll : Relay := { r := acceptAll, y := acceptAll, compile := fun _ _ => some T0 }

theorem relayAll_check (A : Formula) : relayAll.check A [false] = true := by
  simp [Relay.check, unpack, relayAll, acceptAll]

theorem not_sound_relayAll : ¬ Sound relayAll.check :=
  fun h => not_taut_var0 (h (.var 0) [false] (relayAll_check _))

/-! ## (1) The Lean `Prop` is provable for a toy record, with a sound checker. -/

def FTrue : Presentation where
  program := fun _ => rejectAll
  pair := fun _ _ => rejectAll
  relay := fun _ => relayAll
  checkU := fun _ _ _ => true
  contradictionY := fun _ _ => False
  contradictionPair := fun _ _ _ => False

theorem FTrue_has_sound_checker : ∃ q, Sound (FTrue.program q) := ⟨0, sound_rejectAll⟩

theorem murph_true : MurphConjecture FTrue := by
  intro q _
  refine ⟨?_, ⟨[], rfl⟩⟩
  intro k _
  refine ⟨T0, [false], taut_T0, relayAll_check T0, ?_⟩
  intro i p h
  simp [Presentation.instanceAt, FTrue, rejectAll] at h

/-! ## (2) `Laws F` holds, yet `MurphConjecture F` is refuted (Q = reject-all). -/

def FFalse : Presentation where
  program := fun n => match n with | 0 => rejectAll | _ + 1 => relayAll.check
  pair := fun _ _ => acceptAll
  relay := fun _ => relayAll
  checkU := fun _ _ _ => true
  contradictionY := fun _ _ => True
  contradictionPair := fun _ _ _ => True

theorem tableLaws_relayAll : TableLaws relayAll where
  reconstruct := fun _ _ _ _ _ => ⟨[], rfl⟩
  literal := fun _ _ _ => ⟨[], T0, rfl, taut_T0⟩

theorem sim_acceptAll (V : Verifier) : Sim acceptAll V :=
  ⟨1, by decide, fun A p _ => ⟨[], rfl, by simp [size]; omega⟩⟩

theorem laws_FFalse : Laws FFalse where
  table := fun _ => tableLaws_relayAll
  completeR := fun _ _ _ => ⟨[], rfl⟩
  completeY := fun _ _ _ => ⟨[], rfl⟩
  restrictSound := fun _ h => h
  finiteClaims := fun _ =>
    ⟨fun h => absurd h not_sound_acceptAll, fun h => absurd ⟨[], trivial⟩ h⟩
  includeY := fun _ _ _ _ => ⟨[], trivial⟩
  explosion := fun _ _ _ _ => ⟨0, 1, by decide, fun A => ⟨[], rfl, by simp [size]⟩⟩
  recordRun := fun _ _ => sim_acceptAll _
  enumerate := fun _ => ⟨1, rfl⟩

theorem murph_false : ¬ MurphConjecture FFalse := by
  intro h
  obtain ⟨g, _⟩ := h 0 sound_rejectAll
  obtain ⟨A, w, _, _, long⟩ := g 1 (by decide)
  have := long 0 [] rfl
  simp [size] at this
  omega

/-! ## (3) `Laws F` holds and `MurphConjecture F` holds (vacuously). -/

def FVac : Presentation where
  program := fun _ => relayAll.check
  pair := fun _ _ => acceptAll
  relay := fun _ => relayAll
  checkU := fun _ _ _ => true
  contradictionY := fun _ _ => True
  contradictionPair := fun _ _ _ => True

theorem laws_FVac : Laws FVac where
  table := fun _ => tableLaws_relayAll
  completeR := fun _ _ _ => ⟨[], rfl⟩
  completeY := fun _ _ _ => ⟨[], rfl⟩
  restrictSound := fun _ h => h
  finiteClaims := fun _ =>
    ⟨fun h => absurd h not_sound_acceptAll, fun h => absurd ⟨[], trivial⟩ h⟩
  includeY := fun _ _ _ _ => ⟨[], trivial⟩
  explosion := fun _ _ _ _ => ⟨0, 1, by decide, fun A => ⟨[], rfl, by simp [size]⟩⟩
  recordRun := fun _ _ => sim_acceptAll _
  enumerate := fun _ => ⟨0, rfl⟩

theorem murph_vac : MurphConjecture FVac :=
  fun _ s => absurd s not_sound_relayAll

/-- Headline: `Laws` does not decide the Lean conjecture. -/
theorem laws_do_not_decide :
    (Laws FFalse ∧ ¬ MurphConjecture FFalse) ∧ (Laws FVac ∧ MurphConjecture FVac) :=
  ⟨⟨laws_FFalse, murph_false⟩, ⟨laws_FVac, murph_vac⟩⟩

end MurphAudit

#print axioms MurphAudit.murph_true
#print axioms MurphAudit.laws_do_not_decide
