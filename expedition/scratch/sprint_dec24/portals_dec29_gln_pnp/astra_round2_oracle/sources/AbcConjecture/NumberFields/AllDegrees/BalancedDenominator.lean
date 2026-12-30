import AbcConjecture.NumberFields.AllDegrees.Calculus
import AbcConjecture.NumberFields.AllDegrees.Lattice

noncomputable section
namespace AbcNumberFields.DegreeFree
open NumberField Module UniformInequality

def fieldError (F : Type) [Field F] [NumberField F] : ℝ := 1 + Real.log (finrank ℚ F) + logRootDisc F

def BalancedDenominator : Prop := ∀ (F : Type) [Field F] [NumberField F] (ι : Type) (s : Finset ι) (x : ι → F),
  ∃ (m : 𝓞 F) (y : ι → 𝓞 F), m ≠ 0 ∧ lh m ≤ ∑ i ∈ s, AbcVojtaHyperbolicity.ht (x i) + 2 * fieldError F ∧
    ∀ i ∈ s, (y i : F) = m * x i ∧ lh (y i) ≤ ∑ i ∈ s, AbcVojtaHyperbolicity.ht (x i) + 2 * fieldError F

def BalancedDenominatorOf : Prop := BalancedElement → BalancedDenominator

end AbcNumberFields.DegreeFree
