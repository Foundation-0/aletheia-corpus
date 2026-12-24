/- Reading edition
Defines a weight bound for Witt inverse coefficients after clearing powers of the initial
coefficient and proves monotonicity of grade exposure in both parameters.
-/

import P.Arithmetic.A.ArithmeticModelsAndWittPolynomialInputs
import P.Arithmetic.N.NumberFieldReductionAndDegreeEstimates

section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.UniformSelection.WittPolynomialInputs
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial ArithmeticCore.UniformSelection.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
def HasClearedWittInverseWeightBound : Prop := ∀ {ι : Type} (c : ℕ) (wittVec2 : WittVector p (WittCoordinatePolynomial K n ι)), 0 < n →
    wittVec2.coeff 0 ≠ 0 →
  (∀ j < n, wittVec2.coeff j ∈ weightAtMost p _ K 1 (c * (p : ℝ) ^ (j + 1) / p ^ n)) →
  ∀ E : WittVector p (FractionRing (WittCoordinatePolynomial K n ι)), WittVector.map (algebraMap _ _) wittVec2 * E = 1 →
      ∀ j < n,
    ∃ B ∈ weightAtMost p (fun _ : ι => n) K 1 (n * c * (p : ℝ) ^ (j + 1) / p ^ n),
      algebraMap _ _ (wittVec2.coeff 0 ^ (n * p ^ j)) * E.coeff j = algebraMap _ _ B
end

end ArithmeticCore.UniformSelection.WittPolynomialInputs

end

end

section

noncomputable section
namespace ArithmeticCore
open HeightElimination

theorem RuleSystem.IsGradeExposed.mono {T : RuleSystem} {J₀ Q J₁ Q₁ : ℕ} (h : T.IsGradeExposed J₀ Q) (hIndexJ : J₀ ≤ J₁)
    (hQ : Q ≤ Q₁) :
    T.IsGradeExposed J₁ Q₁ := by
  intro J hJ' y hy
  refine h J (le_trans (Nat.cast_le.2 hIndexJ) hJ') y
      ⟨hy.zero, hy.adm, fun v hv l => le_trans ?_ (hy.small v hv l), hy.wt, hy.sum_product_of_injective_placement⟩
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hQ) (Real.log_nonneg (le_max_left _ _))

end ArithmeticCore

end

end
