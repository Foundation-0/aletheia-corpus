module

public import AbcConjecture.Foundations.Models.FiltrationModel
public import AbcConjecture.Foundations.Places.FormalWords

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

variable {K : Type} [Field K] {M : FiniteLengthSystem.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def HasUnits [DecidableEq ρ] (v : Matrix ρ κ ℤ) : Prop := ∀ j, ∃ i, ∀ j', v j' i = if j' = j then 1 else 0

def joinDegreeIntegrand (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) : ℝ :=
  FiniteLengthSystem.lg (colSpan v fun i => (y i).step (b - β i)) - if b < 0 then (Fintype.card ρ : ℝ) else 0
def jd (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : ℝ := ∫ b, joinDegreeIntegrand v y β b

theorem colSpan_eq_span (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) : colSpan v U = PP.Sub.span (intCastMatrix₂ K v) U :=
  (FiniteLengthSystem.span_eq_iSup (intCastMatrix₂ K v) U).symm

def normalTail (d b : ℝ) : ℝ := (ProbabilityTheory.gaussianReal 0 1).real {z | b ≤ d * z}

def stepAtom {A : Type} (y : A → M.F) (p : A × ℝ) : M.Sub Unit := (y p.1).step p.2

end AbcFoundations
