/- Reading edition
Defines explicit parameter functions and degree bounds for the Thue-Siegel/Roth argument on
squarefree binary forms, and states the parameter admissibility, auxiliary nonvanishing,
restricted-to-full-range extension, and Chernoff-to-Roth reduction propositions.
-/

import P.Roth.B.BinomialTailThueSiegelVariants
import P.Roth.A.AuxiliaryPolynomialReductions

section

namespace ArithmeticCore.WeightedFormValues

def rothBaseParameter (n d t : ℕ) : ℕ := 32 * n * d ^ 2 * (t + 1)

def certificateDegreeBound (S N : ℕ) : ℕ := (N + 1) ^ 2 ^ S

def rothDegreeCorrection (n d t : ℕ) : ℕ := (d - 1) * (n + 2) * (rothBaseParameter n d t + 1)

def rothTotalDegreeBound (n d t : ℕ) : ℕ := certificateDegreeBound (2 * (n - 1)) (rothBaseParameter n d t) + rothDegreeCorrection n d t + 4 * n

def rothIndexBound (n d t : ℕ) : ℕ := 6 * rothTotalDegreeBound n d t + rothBaseParameter n d t + 8 * (d + 2)

def logHeightThresholdConstant (J₀ Q k : ℕ) : ℕ := (J₀ + Q + 1) * (k + 1) ^ 2

def fullRangeConstant (C d : ℕ) : ℕ := (C + 1) * (d + 2) ^ 2

def rothConstantFromSelection (B : ℕ → ℕ) (n d t : ℕ) : ℕ := fullRangeConstant (logHeightThresholdConstant (B (rothIndexBound n d t)) (B (rothIndexBound n d t)) (rothIndexBound n d t)) d

def chernoffDimensionParameter (d t : ℕ) : ℕ := 12 * (Nat.log 2 d + 1) * (t + 1) ^ 2 + 2

def chernoffStepParameter (t : ℕ) : ℕ := 12 * t + 11

def rothConstantFromChernoff (C : ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ := (d + 4) * (C (chernoffDimensionParameter d t) d (chernoffStepParameter t) + 8 * (d + 2) * (t + 1))

end ArithmeticCore.WeightedFormValues

noncomputable section
namespace ArithmeticCore.WeightedFormValues
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial

def rothCoordinateMonomials : ℕ → Fin 2 → MvPolynomial (Fin 3) ℤ
  | 0 => ![X 1, 1]
  | _ + 1 => ![X 0, X 1]

def rothMonomialExponents (K g : ℕ) : ℕ → Fin 2 → ℕ
  | 0 => ![K, 0]
  | _ + 1 => ![g, g]

def rothVanishingThresholds (γ₀ γ₁ : ℝ) : ℕ → ℝ
  | 0 => γ₀
  | _ + 1 => γ₁

def RothAuxiliaryNonvanishingAtGraphPoint (p : ℕ) [Fact p.Prime] (n k K h : ℕ) (F : MvPolynomial (Fin 2) ℤ) (x y : ℤ) (τ : Fin 3 → ℝ)
    (γ₀ γ₁ : ℝ) : Prop :=
  ∃ P ∈ null p (PrimeCoordinates.PrimeFieldClosure p) n k (fun j => aeval (wittVariables p (fun _ : Fin 3 => n) (PrimeCoordinates.PrimeFieldClosure p)) (graphRelationPoly F j)) τ
      (rothVanishingThresholds γ₀ γ₁)
      (fun j f => wittFrobeniusSubstitution p _ _ (MvPolynomial.map (Int.castRingHom _) (rothCoordinateMonomials j f)) ^ rothMonomialExponents K (3 * h) j f) 2,
    ev (PrimeCoordinates.PrimeFieldClosure p) (fun _ : Fin 3 => n) (integerWittPoint p (PrimeCoordinates.PrimeFieldClosure p) (graphPoint F x y)) P ≠ 0

def RothNonvanishingHypothesis (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop :=
  ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F → evalBinaryPoly F 1 0 ≠ 0 →
  ∃ D : ℤ, D ≠ 0 ∧ integerLogHeight D ≤ k * (1 + Real.log (binaryPolyCoeffL1Norm F)) ∧
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → evalBinaryPoly F x y ≠ 0 →
  ∀ (p : ℕ) (_ : Fact p.Prime), k < p → ¬ (p : ℤ) ∣ x * y * D →
  ∀ (lam s : ℝ) (τ : Fin 3 → ℝ), 0 ≤ lam → 0 ≤ s → 0 ≤ τ 0 → τ 0 ≤ (1 + s) * lam → 0 ≤ τ 1 →
    τ 1 ≤ (1 + s) * lam → 0 ≤ τ 2 → τ 2 ≤ (d * (1 + s) - κ) * lam →
    RothAuxiliaryNonvanishingAtGraphPoint p n k K h F x y τ (lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1))) (lam * (4 * h * (1 + s)))

def RothParameterConditions (n d k K h e t₀ : ℕ) (κ : ℝ) : Prop :=
  1 ≤ t₀ ∧ 1 ≤ h ∧ 4 ≤ K + e ∧ 0 < n ∧ n ≤ k ∧ 3 * h ≤ k ∧ K + e ≤ k ∧ 4 * (d + 2) ≤ k ∧ 0 ≤ κ ∧
    κ * ((t₀ : ℝ) - 1) ≤ K + e + 1 ∧ (e : ℝ) + 1 + 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 1)

def RothParametersExist (adm : ℕ → ℕ → ℝ → Prop) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∃ K h e t₀ : ℕ, RothParameterConditions n d (rothIndexBound n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1)) ∧
      RothNonvanishingHypothesis n d (rothIndexBound n d t) K h e t₀ (κ + 1 / ((t : ℝ) + 1))

def ThueSiegelRothParametersExist : Prop := RothParametersExist ThueSiegelAdmissible

def CoprimeFormValueLogBoundFamily (adm : ℕ → ℕ → ℝ → Prop) (C : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n d t : ℕ, 2 ≤ n → 3 ≤ d → ∀ κ : ℝ, adm n d κ → 1 / ((t : ℝ) + 1) ≤ d - κ →
    ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F → CoprimeFormValueLogBound d κ (1 / ((t : ℝ) + 1)) (C n d t) F

def RestrictedRangeFormValueBound (d : ℕ) (κ C : ℝ) (F : MvPolynomial (Fin 2) ℤ) : Prop :=
  ∀ x y : ℤ, 0 < x → 0 < y → IsCoprime x y → x ≤ (d + 2) * y → y ≤ (d + 2) * x → evalBinaryPoly F x y ≠ 0 →
    C * (1 + Real.log (binaryPolyCoeffL1Norm F)) ≤ Real.log (min x y : ℝ) →
    ((d : ℝ) - κ) * Real.log (min x y : ℝ) < Real.log |(evalBinaryPoly F x y : ℝ)|

def SelectionImpliesRestrictedRangeBound : Prop :=
  ∀ (n d k K h e t₀ J₀ Q : ℕ) (κ : ℝ), 3 ≤ d → RothParameterConditions n d k K h e t₀ κ → RothNonvanishingHypothesis n d k K h e t₀ κ →
    PrimeSelectionVanishing (Fin 3) Unit (Fin 2) n 2 k J₀ Q →
    ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F → evalBinaryPoly F 1 0 ≠ 0 → RestrictedRangeFormValueBound d κ (logHeightThresholdConstant J₀ Q k) F

def RestrictedRangeImpliesFullBound : Prop :=
  ∀ (d C : ℕ) (κ : ℝ), 3 ≤ d →
    (∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F → evalBinaryPoly F 1 0 ≠ 0 → RestrictedRangeFormValueBound d κ C F) →
    ∀ F : MvPolynomial (Fin 2) ℤ, SquarefreeHomogeneousForm d F → CoprimeFormValueLogBound d κ 0 (fullRangeConstant C d) F

def ChernoffImpliesRothApproximation : Prop := ∀ C : ℕ → ℕ → ℕ → ℕ, CoprimeFormValueBoundWithConstantChernoff C → RothTypeApproximationWithConstant (rothConstantFromChernoff C)

end ArithmeticCore.WeightedFormValues
