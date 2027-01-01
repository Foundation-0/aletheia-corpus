import Mathlib.Probability.ProductMeasure
import Mathlib.Tactic.Linarith
/-! # Borel event rankings on the Cantor cube -/
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace Prognostics.Borel
abbrev Board := ℕ → Bool
abbrev Event := Set Board
abbrev Ranking := Event → Event → Prop
abbrev Bias := Set.Icc (0 : ℝ) 1

def coin (p : Bias) : Measure Bool :=
  ENNReal.ofReal p.val • Measure.dirac true + ENNReal.ofReal (1 - p.val) • Measure.dirac false

instance coin_isProbabilityMeasure (p : Bias) : IsProbabilityMeasure (coin p) := by
  constructor
  simp only [coin, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add p.property.1 (sub_nonneg.mpr p.property.2),
    show p.val + (1 - p.val) = 1 by linarith, ENNReal.ofReal_one]

def bern (p : Bias) : Measure Board := Measure.infinitePi (fun _ : ℕ => coin p)
instance bern_isProbabilityMeasure (p : Bias) : IsProbabilityMeasure (bern p) := by
  unfold bern
  infer_instance

def rho (t : ℕ → ℕ) (x : Board) : Board := x ∘ t
def even (x : Board) : Board := fun n => x (2*n)
def odd (x : Board) : Board := fun n => x (2*n+1)
def interleave (x y : Board) : Board :=
  fun n => if n % 2 = 0 then x (n / 2) else y (n / 2)
def sect (E : Event) (y : Board) : Event := {x | interleave x y ∈ E}

def Supported (s : Set ℕ) (E : Event) : Prop :=
  ∀ ⦃x y : Board⦄, Set.EqOn x y s → (x ∈ E ↔ y ∈ E)
def Null (r : Ranking) (E : Event) : Prop := r E ∅
def Tied (r : Ranking) (E F : Event) : Prop := r E F ∧ r F E

structure SectionOrder (r : Ranking) : Prop where
  refl : ∀ {E : Event}, MeasurableSet E → r E E
  trans : ∀ {E F G : Event}, MeasurableSet E → MeasurableSet F → MeasurableSet G →
    r E F → r F G → r E G
  pos : ∀ {E : Event}, MeasurableSet E → r ∅ E
  cancel : ∀ {D E F : Event}, MeasurableSet D → MeasurableSet E → MeasurableSet F →
    Disjoint D E → Disjoint D F → (r E F ↔ r (D ∪ E) (D ∪ F))
  perm : ∀ (σ : Equiv.Perm ℕ) {E : Event}, MeasurableSet E → Tied r E (rho σ ⁻¹' E)
  cong : ∀ {E F : Event}, MeasurableSet E → MeasurableSet F →
    (∀ y : Board, r (sect E y) (sect F y)) → r E F

def WeakIndependence (r : Ranking) : Prop :=
  ∀ {E F : Event}, MeasurableSet E → MeasurableSet F →
    Null r ((even ⁻¹' E) ∩ (odd ⁻¹' F)) →
    Null r (even ⁻¹' E) ∨ Null r (odd ⁻¹' F)

structure Prognostic (r : Ranking) : Prop extends SectionOrder r where
  nontrivial : ¬ Null r Set.univ
  wi : WeakIndependence r

def bernOrder (p : Bias) : Ranking := fun E F => bern p E ≤ bern p F
def profileOrder (P : Set Bias) : Ranking := fun E F => ∀ p ∈ P, bern p E ≤ bern p F
def Represents (r : Ranking) (P : Set Bias) : Prop :=
  ∀ {E F : Event}, MeasurableSet E → MeasurableSet F → (r E F ↔ ∀ p ∈ P, bern p E ≤ bern p F)
def UniversalComparison (r : Ranking) : Prop :=
  ∀ {E F : Event}, MeasurableSet E → MeasurableSet F → (∀ p : Bias, bern p E ≤ bern p F) → r E F
def UniversalNullity (r : Ranking) : Prop :=
  ∀ {E : Event}, MeasurableSet E → (∀ p : Bias, bern p E = 0) → Null r E

theorem measurable_rho (t : ℕ → ℕ) : Measurable (rho t) :=
  measurable_pi_lambda _ (fun i => measurable_pi_apply (t i))

theorem supported_rho (t : ℕ → ℕ) (E : Event) : Supported (Set.range t) (rho t ⁻¹' E) := by
  intro x y h
  have hxy : rho t x = rho t y := funext fun n => h (Set.mem_range_self n)
  exact iff_of_eq (congrArg (· ∈ E) hxy)

end Prognostics.Borel
