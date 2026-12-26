/- Reading edition
Defines the Witt order, substitution exponents, recursive stage costs and weight
thresholds, and compares the two exponents used in the auxiliary relations.
-/

import P.ExplicitBounds.P.PresentationEquationPolynomials
import P.ExplicitBounds.M.MultiIndexPresentationBounds

noncomputable section
namespace ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
open ArithmeticCore ArithmeticCore.Roth2 ArithmeticCore.Roth2.Subspace2

def orderScale (N t : ℕ) : ℕ := 64 * N * (t + 1)
def wittOrder (N q t : ℕ) : ℕ := orderScale N t ^ 2 * (2 * importedKappa6 N q) - 1
def substitutionPower (N q t : ℕ) : ℕ := 48 * N * (wittOrder N q t + 1) * (t + 1)
def initialExponent (N q d t : ℕ) : ℕ := (4 * wittOrder N q t + 4) * (wittOrder N q t + 1) * (substitutionPower N q t +
    1) + 8 * importedKappa11 N
    q d t + 5
def weightDenominator (N q d t : ℕ) : ℕ := d * ((wittOrder N q t + 1) * N * (importedKappa9 N q t + importedKappa8 N q) + 1)
def baseWeightBound (N q d t : ℕ) : ℕ := N * (importedKappa9 N q t + importedKappa8 N q) * initialExponent N q d t
def complementProductExponent (N q t : ℕ) : ℕ := (substitutionPower N q t - wittOrder N q t) * importedKappa9 N q t
def scalarExponent (N q t : ℕ) : ℕ := importedKappa9 N q t * N * substitutionPower N q t
def stageIncrement (N q d t : ℕ) : ℕ := homogeneousDegreeBound (wittOrder N q t) (baseWeightBound N q d t)
def stageOverhead (N q d t u : ℕ) : ℕ :=
  d * N * (u + 1) * (2 * initialExponent N q d t * (2 * importedKappa11 N q d t * weightDenominator N q d t + 2 *
      importedKappa11 N q d t) + initialExponent
      N q d t +
    2 * stageIncrement N q d t * N)
def stageCost2 (N q d t u : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => d * stageIncrement N q d t
  | j + 2 => stageCost2 N q d t u (j + 1) + stageIncrement N q d t +
      (d - 1) * (4 * (stageCost2 N q d t u (j + 1) + stageIncrement N q d t) + 2 + stageOverhead N q d t u)
def stageExponent3 (N q d t u j : ℕ) : ℕ := 4 * (stageCost2 N q d t u (j - 1) + stageIncrement N q d t) + 2 + stageOverhead N q d t u
def nullExponent (N q d t u : ℕ) : ℕ → ℕ
  | 0 => initialExponent N q d t
  | j + 1 => stageExponent3 N q d t u (j + 2)
def typeCount (N q _t : ℕ) : ℕ := q * N
def substitutionScale (N q t : ℕ) : ℕ := 8 * N * substitutionPower N q t * (t + 1)
def defaultVariableWeight (N q d t : ℕ) : ℕ :=
  4 * importedKappa11 N q d t * weightDenominator N q d t + 4 * importedKappa11 N q d t + scalarExponent N q t * typeCount N q t * (8 * d * N + 8) +
      4 * N + 4
def complexityBound (N q d t u : ℕ) : ℕ :=
  (N + q + d + t + u + wittOrder N q t + substitutionPower N q t + importedKappa11 N q d t + initialExponent N q d t +
      weightDenominator N q d t + scalarExponent N q t +
    baseWeightBound N q d t + stageIncrement N q d t + stageOverhead N q d t u + stageCost2 N q d t u (d +
        1) + stageExponent3 N q d t u (d + 1) +
    defaultVariableWeight N q d t + typeCount N q t + 10) ^ 8

def variableWeight (N q d t : ℕ) (c : Fin d → Fin N → ℝ) (h' : ℝ) : PresentationVariable N q d → ℝ
  | .inl _ => 2
  | .inr (.inl _) => 2 * importedKappa11 N q d t + 1 / (2 * weightDenominator N q d t)
  | .inr (.inr (.inl (ρ, i, _))) => 2 * importedKappa11 N q d t + c ρ i + 1 / (2 * weightDenominator N q d t)
  | .inr (.inr (.inr (.inl ρ))) =>
    3 * importedKappa11 N q d t - (importedKappa9 N q t * ∑ i, c ρ i + N * importedKappa8 N q) + 1 / (2 * weightDenominator N q d t)
  | .inr (.inr (.inr (.inr (.inr (.inr (.inr k)))))) =>
    (![(2 * importedKappa11 N q d t : ℝ), (2 * importedKappa11 N q d t + 1 / (2 * weightDenominator N q d t)) * weightDenominator N q d t + 2 * importedKappa11
        N q d t,
      defaultVariableWeight N q d t, (1 + 1 / (4 * d)) * h', (1 + 1 / (4 * d)) * h', N, defaultVariableWeight N q d t,
          defaultVariableWeight N q d t] :
              Fin 8 → ℝ) k
  | _ => defaultVariableWeight N q d t

def nullWeightThreshold (N q d t u : ℕ) (h' : ℝ) : ℕ → ℝ
  | 0 => d * (2 * importedKappa11 N q d t * weightDenominator N q d t + importedKappa11 N q d t + 1) * initialExponent N q d t
  | j + 1 => d * (initialExponent N q d t * ((2 * importedKappa11 N q d t + 1 / (2 * weightDenominator N q d t)) *
      weightDenominator N q d t + 2 * importedKappa11 N
      q d t) +
      stageIncrement N q d t * N) + (1 + 1 / (4 * d)) * h' * stageCost2 N q d t u (j + 2)

theorem uProductExponent_le_scalarExponent {N : ℕ} (q t : ℕ) (hN : 1 ≤ N) : complementProductExponent N q t ≤ scalarExponent N q t :=
  (Nat.mul_le_mul_right _ (Nat.sub_le _ _)).trans <| (mul_comm _ _).trans_le <|
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hN)

end ArithBounds.SubspaceTheorem2.AuxiliaryPolynomial
