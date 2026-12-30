module

public import AbcConjecture.Foundations.JetTheory.WindowJets

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone
variable {p : ℕ} [Fact p.Prime] {W : ResData p} {D : Digits W} {n : ℕ} {η : ℝ} {Λ : Finset ℝ}

def comb₁ (T : ∀ l : Λ, Window D n η l) (a : Λ × Fin n → ℝ≥0) : UniformVariablePoint W n := fun E =>
  finsetBoxSum Finset.univ fun q : Λ × Fin n => a q • (T q.1).G (q.2 + 1) E
def ComplementaryDigitBandSum (D : Digits W) (n : ℕ) (η : ℝ) (Λ : Finset ℝ) : UniformVariablePoint W n := digitSum D n fun _ => 1 - ∑ l ∈ Λ, windowIndicator η l

end AbcFoundations.JetTheory
