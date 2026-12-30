module

public import AbcConjecture.Foundations.JetTheory.Lifts.RationalCurve
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity
import AbcConjecture.Foundations.JetTheory.Lifts.Induction.Periodicity
import AbcConjecture.Foundations.JetTheory.Lifts.Induction.ClippedMean

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone

variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ} (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem g_two {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, SmallLifts d n C₀ j a c → Two d n C₀ j a' C' :=
  Chain.two hA h₀ hj a'
theorem g_three {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, Two d n C₀ j a c → Three d n C₀ j a' C' :=
  Chain.three hA h₀ hj a'
theorem g_four {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, Three d n C₀ j a c → SmallLifts d n C₀ j a c → Four d n C₀ j a' C' :=
  Chain.four hA h₀ hj a'
theorem g_five {j : ℕ} (hj : j < n) (a' : ℕ) :
    ∃ a : ℕ, ∀ c : ℕ, ∃ C' : ℕ, Four d n C₀ j a c → SmallLifts d n C₀ (j + 1) a' C' :=
  Chain.five hA h₀ hj a'
set_option linter.unusedSectionVars false in
theorem smallLifts_zero (a : ℕ) : SmallLifts d n C₀ 0 a 0 :=
  Chain.smallLifts_base hA a

end AbcFoundations.JetTheory
