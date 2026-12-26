/- Reading edition
Defines numerical parameters for a polynomial presentation, including logarithmic scales,
an iterated power degree bound, recursive exponents, and weights for variables and stages.
-/

import P.ExplicitBounds.S.SubspacePolynomialPresentation
section

noncomputable section
namespace ArithBounds.SubspaceTheorem2
def presentationScaleBase (N t : ℕ) : ℕ := 8 * N * (t + 1) + 1
def presentationLogScale (N q : ℕ) : ℕ := 2 * (Nat.log 2 (q * N) + 4)
def presentationQuadraticDegree (N q t : ℕ) : ℕ := presentationScaleBase N t ^ 2 * presentationLogScale N q - 1
def presentationReducedDegree (N q t : ℕ) : ℕ := presentationScaleBase N t ^ 2 * presentationLogScale N q - presentationScaleBase N t *
    presentationLogScale N q - 1
def presentationWeightOffset (N q t : ℕ) : ℕ := 3 * presentationScaleBase N t * presentationLogScale N q + 1
def presentationWeightBase (N q d t : ℕ) : ℕ := 2 * d * N ^ 2 * (presentationReducedDegree N q t + presentationWeightOffset N q t) + 1
def presentationInitialExponent (N q d t : ℕ) : ℕ := 4 * presentationQuadraticDegree N q t + 8 * presentationWeightBase N q d t + 5
def presentationEnergyExponent (N q d t : ℕ) : ℕ := d * (N * (presentationReducedDegree N q t + presentationWeightOffset N q t) ^ 2 + 1)
def presentationDegreeScale (N q d t : ℕ) : ℕ := N * (presentationReducedDegree N q t + presentationWeightOffset N q t) * presentationInitialExponent N q d t
def scaledShiftBound (N q t : ℕ) : ℕ := 16 * N * presentationQuadraticDegree N q t * (t + 1)
def shiftDifferenceBound (N q t : ℕ) : ℕ := (scaledShiftBound N q t - presentationQuadraticDegree N q t) * presentationReducedDegree N q t
def presentationHomogeneousDegreeBound (N q d t : ℕ) : ℕ := (2 * presentationDegreeScale N q d t) ^ 4 ^ presentationQuadraticDegree N q t +
    (presentationQuadraticDegree N q t + 1) * presentationDegreeScale N q d t
def presentationRecurrenceOffset (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * presentationInitialExponent N q d t * (2 * presentationWeightBase N q d t * presentationEnergyExponent N q d t + 2 *
      presentationWeightBase N q d t) + presentationInitialExponent N q d t +
    2 * presentationHomogeneousDegreeBound N q d t * N)
def presentationAccumulatedDegree (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * presentationHomogeneousDegreeBound N q d t
  | j + 2 => presentationAccumulatedDegree N q d t u (j + 1) + presentationHomogeneousDegreeBound N q d t +
      (d - 1) * (4 * (presentationAccumulatedDegree N q d t u (j + 1) + presentationHomogeneousDegreeBound N q d t) +
          2 + presentationRecurrenceOffset N q d t u)
def presentationStepExponent (N q d t u j : ℕ) : ℕ := 4 * (presentationAccumulatedDegree N q d t u (j - 1) +
    presentationHomogeneousDegreeBound N q d t) + 2 + presentationRecurrenceOffset N q d t u
def presentationExponentSequence (N q d t u : ℕ) : ℕ → ℕ
  | 0 => presentationInitialExponent N q d t
  | j + 1 => presentationStepExponent N q d t u (j + 2)
def presentationUniformWeight (N q d t : ℕ) : ℕ :=
  4 * presentationWeightBase N q d t * presentationEnergyExponent N q d t + shiftDifferenceBound N q t * q * N + 4 *
      presentationWeightBase N q d t + 4 * N + 4
def auxiliaryBound (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + presentationQuadraticDegree N q t + scaledShiftBound N q t + presentationWeightBase N q d t + presentationInitialExponent N q d t +
      presentationEnergyExponent N q d t + shiftDifferenceBound N q t + presentationDegreeScale
      N q d t +
    presentationHomogeneousDegreeBound N q d t + presentationRecurrenceOffset N q d t u +
        presentationAccumulatedDegree N q d t u (d + 1) + presentationStepExponent N q d t u (d +
        1) + presentationUniformWeight N q d t + 10) ^ 8

def presentationVariableWeight (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : PresentationVariable N q d → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * presentationWeightBase N q d t + 1 / (2 * presentationEnergyExponent N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * presentationWeightBase N q d t + c ρ i + 1 / (2 * presentationEnergyExponent N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * presentationWeightBase N q d t - (presentationReducedDegree N q t * ∑ i, c ρ i + N * presentationWeightOffset N q t) + 1 / (2 * presentationEnergyExponent N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * presentationWeightBase N q d t : ℝ), (2 * presentationWeightBase N q d t + 1 / (2 * presentationEnergyExponent N q d t)) *
        presentationEnergyExponent N q d t + 2 * presentationWeightBase N q d
        t, presentationUniformWeight N q d t,
      (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, presentationUniformWeight N q d t,
          presentationUniformWeight N q d t] : Fin 8 → ℝ) k
  | _ => presentationUniformWeight N q d t

def presentationStageWeightBound (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * presentationWeightBase N q d t * presentationEnergyExponent N q d t + presentationWeightBase N q d t + 1) * presentationInitialExponent N q d t
  | j + 1 => d * (presentationInitialExponent N q d t * ((2 * presentationWeightBase N q d t + 1 / (2 * presentationEnergyExponent N q d t)) *
      presentationEnergyExponent N q d t + 2 * presentationWeightBase N q
      d t) +
      presentationHomogeneousDegreeBound N q d t * N) + (1 + 1 / (4 * d)) * h' * presentationAccumulatedDegree N q d t u (j + 2)

end ArithBounds.SubspaceTheorem2
