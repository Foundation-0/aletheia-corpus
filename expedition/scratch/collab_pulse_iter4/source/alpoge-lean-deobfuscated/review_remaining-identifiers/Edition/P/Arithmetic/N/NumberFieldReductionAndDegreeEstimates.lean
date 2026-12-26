/- Reading edition
Defines the reduction from integer to number field prime selection and proves auxiliary
degree lower bounds, radical nonnegativity and the degree zero height bound.
-/

import P.Arithmetic.H.HeightEliminationFramework

section

noncomputable section
namespace ArithmeticCore
open HeightElimination

def numberFieldVanishingReduction (fieldSizeBound : ℕ → ℕ) : Prop :=
  (∀ k, k ^ 2 ≤ fieldSizeBound k) ∧
  ∀ (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] (n s k J₀ Q : ℕ), Fintype.card ι ≤ k →
      Fintype.card κ ≤ k →
    d ≤ k → 0 < n → n ≤ k → s ≤ k → PrimeSelectionBound (ι × Fin d) (κ × Fin d) Unit n s (fieldSizeBound k) J₀ Q →
    NumberFieldPrimeSelectionBound d ι κ n s k J₀ ((Q + 1) * fieldSizeBound k)

theorem encode_lower_bounds2 {d r : ℕ} (s l m κ : ℕ) (hd : 1 ≤ d) (hr : 2 ≤ r) :
    Fintype.card (AuxVar2 r) ≤ requiredDegree d r s l m κ ∧ 7 ≤ requiredDegree d r s l m κ ∧ d + 1 ≤ requiredDegree d r s l m κ ∧ m + 1 ≤
        requiredDegree d r s l m κ := by
  have h1 : m + 1 ≤ baseMultiplicity m * (l + s + 1) + degreeStepFactor d κ (d + 1) := by
    have : m + 1 ≤ baseMultiplicity m := by unfold baseMultiplicity; nlinarith
    nlinarith [Nat.zero_le (degreeStepFactor d κ (d + 1)), Nat.zero_le (baseMultiplicity m * (l + s))]
  have h2 : 4 ≤ r ^ 2 := by nlinarith
  have h3 : r ^ 4 = r ^ 2 * r ^ 2 := by ring
  have h4 : Fintype.card (AuxVar2 r) = 11 + (3 + 3 * (r ^ 2 + 1)) := by simp
  obtain ⟨X, hX⟩ : ∃ X, X = baseMultiplicity m * (l + s + 1) + degreeStepFactor d κ (d + 1) := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = r ^ 2 := ⟨_, rfl⟩
  rw [requiredDegree, h4, h3, ← hX, ← hy]
  rw [← hX] at h1
  rw [← hy] at h2
  have h5 : 100 * d * (y * y) ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_right _ (by omega)
  have hYYLe : y * y ≤ d * (y * y) := Nat.le_mul_of_pos_left _ hd
  have h7 : d ≤ d * (y * y) := Nat.le_mul_of_pos_right _ (by positivity)
  have hXLe : X ≤ 100 * d * (y * y) * X := Nat.le_mul_of_pos_left _ (by positivity)
  have h4YLe : 4 * y ≤ y * y := Nat.mul_le_mul_right _ h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith

theorem two_le_deg_param (d t : ℕ) : 2 ≤ exponentR d t := by
  have : 0 < 2 ^ (d + 2) := by positivity
  unfold exponentR
  nlinarith

theorem logarithmic_radical_nonneg {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ StatementData.logarithmicRadical2 x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
      (Nat.cast_nonneg _)

theorem height_conductor_bound_zero (ε A : ℝ) : StatementData.FieldInequalityAt 0 ε A := fun F _ _ h => absurd h Module.finrank_pos.ne'

end ArithmeticCore
