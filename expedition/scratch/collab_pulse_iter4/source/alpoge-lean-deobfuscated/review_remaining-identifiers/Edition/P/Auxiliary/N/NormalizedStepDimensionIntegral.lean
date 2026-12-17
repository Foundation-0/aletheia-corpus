/- Reading edition
Defines the normalized step dimension of a column span of graded filtrations, its integral
over thresholds, a Gaussian tail probability, and a selector condition on integer
matrices.
-/

module
public import P.Auxiliary.G.GaussianFiltrationModelAxiomsPart2
public import P.Auxiliary.L.LatticeExpressionNormalForms

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
set_option warn.classDefReducibility false
universe u

variable {K : Type} [Field K] {M : FiniteRankModel.{u} K} {ρ κ : Type} [Fintype ρ] [Fintype κ]

def HasStandardBasisColumns [DecidableEq ρ] (v : Matrix ρ κ ℤ) : Prop := ∀ j, ∃ i, ∀ j', v j' i = if j' = j then 1 else 0

def normalizedStepDimension (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) (b : ℝ) : ℝ :=
  FiniteRankModel.size2 (columnSpan v fun i => (y i).step (b - β i)) - if b < 0 then (Fintype.card ρ : ℝ) else 0
def integratedStepDimension (v : Matrix ρ κ ℤ) (y : κ → M.F) (β : κ → ℝ) : ℝ := ∫ b, normalizedStepDimension v y β b

theorem columnSpan_eq_span_cast (v : Matrix ρ κ ℤ) (U : κ → M.Sub Unit) : columnSpan v U = SubmoduleModel.Sub.columnImageSpan (intMatrixCast K v) U :=
  (Finset.sup_univ_eq_iSup _).symm

def scaledGaussianTail (d b : ℝ) : ℝ := (ProbabilityTheory.gaussianReal 0 1).real {z | b ≤ d * z}

def indexedStep {A : Type} (y : A → M.F) (p : A × ℝ) : M.Sub Unit := (y p.1).step p.2

end AuxiliaryTheory
