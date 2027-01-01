import Prognostics.Borel.Matching
import Prognostics.Borel.NullComplete
import Prognostics.Borel.SelectionCharacterization
import Prognostics.Borel.SelectionSupport
import Prognostics.Borel.RepresentationReconstruction

/-!
# Characterization of Borel prognostics

The product σ-algebra on the countable binary cube is its Borel σ-algebra.
Every section preorder is a pointwise comparison over a unique set of biases.
Weak independence and nontriviality select a single bias.  The equivalence
at the end is on literal relations on the Borel events, so no irrelevant
values on other subsets enter either its injectivity or its surjectivity.
-/

open MeasureTheory Set
noncomputable section

namespace Prognostics.Borel

theorem board_measurableSpace_eq_borel :
    (inferInstance : MeasurableSpace Board) = borel Board :=
  BorelSpace.measurable_eq

/-- The structural comparison theorem, with no assumptions beyond the
section preorder axioms. -/
theorem bernoulli_dominance {r : Ranking} (hr : SectionOrder r) :
    UniversalComparison r :=
  hr.universalComparison hr.universalNullity

theorem sectionOrder_iff (r : Ranking) :
    SectionOrder r ↔ ∃! P : Set Bias, Represents r P := by
  constructor
  · exact fun hr => hr.existsUnique_represents (bernoulli_dominance hr)
  · rintro ⟨P, hP, _⟩
    exact hP.sectionOrder

/-- Bernoulli characterization including biases zero and one. -/
theorem prognostic_iff (r : Ranking) :
    Prognostic r ↔ ∃! p : Bias, ∀ {E F : Event}, MeasurableSet E → MeasurableSet F →
      (r E F ↔ bern p E ≤ bern p F) := by
  constructor
  · exact fun hr => hr.bernoulli_characterization (bernoulli_dominance hr.toSectionOrder)
  · rintro ⟨p, hp, _⟩
    have h : Represents r {p} := by
      intro E F hE hF
      rw [hp hE hF]
      simp
    exact h.prognostic

/-- The exact extra case left by omission of nontriviality. -/
theorem without_nontriviality {r : Ranking} (hr : SectionOrder r) :
    WeakIndependence r ↔
      (∀ {E F : Event}, MeasurableSet E → MeasurableSet F → r E F) ∨
      (∃! p : Bias, Represents r {p}) :=
  hr.weakIndependence_iff_cases (bernoulli_dominance hr)

theorem empirical_identification {r : Ranking} (hr : Prognostic r) :
    ∃ p : Bias, Represents r {p} ∧
      (∀ q : Bias, ¬ Null r (frequencySet q) ↔ q = p) ∧
      Null r (frequencySet p)ᶜ ∧
      ∀ {E : Event}, MeasurableSet E → (Null r E ↔ bern p E = 0) :=
  hr.empirical_bias (bernoulli_dominance hr.toSectionOrder)

def sectionPreorders : (Set Bias)ᵒᵈ ≃o BorelSectionOrder :=
  sectionOrderAntiIso fun _ => bernoulli_dominance

/-- Prognostics, identified by their restrictions to Borel sets. -/
abbrev BorelPrognostic :=
  {R : BorelEvent → BorelEvent → Prop // ∃ r : Ranking, Prognostic r ∧ onBorel r = R}

def bernoulliPrognostic (p : Bias) : BorelPrognostic :=
  ⟨onBorel (bernOrder p), bernOrder p, bern_prognostic p, rfl⟩

theorem bernoulli_bijective : Function.Bijective bernoulliPrognostic := by
  constructor
  · intro p q hpq
    exact bernOrder_onBorel_injective (congrArg Subtype.val hpq)
  · rintro ⟨_, r, hr, rfl⟩
    obtain ⟨p, hp, _⟩ := (prognostic_iff r).mp hr
    refine ⟨p, Subtype.ext ?_⟩
    funext E F
    exact propext (hp E.property F.property).symm

/-- The map in the main theorem of the manuscript. -/
def bernoulliEquiv : Bias ≃ BorelPrognostic :=
  Equiv.ofBijective bernoulliPrognostic bernoulli_bijective

theorem bernoulliEquiv_apply (p : Bias) (E F : BorelEvent) :
    (bernoulliEquiv p).val E F ↔ bern p E.val ≤ bern p F.val := Iff.rfl

theorem bernoulliEquiv_inverse (r : BorelPrognostic) (E F : BorelEvent) :
    r.val E F ↔ bern (bernoulliEquiv.symm r) E.val ≤ bern (bernoulliEquiv.symm r) F.val := by
  rw [← bernoulliEquiv_apply, Equiv.apply_symm_apply]

end Prognostics.Borel
