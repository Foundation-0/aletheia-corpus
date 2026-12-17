/- Reading edition
Proves restricted bounded forms are closed under constants, zero, sums, and products, and
shows coefficients of weighted ray polynomial evaluations remain restricted forms of the
corresponding weight.
-/

import P.SpecialSubvarieties.R.RestrictedArithmeticActionAndForms
set_option autoImplicit false
noncomputable section
namespace Siegel4.FiniteIndexZilberPink
open Matrix Complex MvPolynomial Siegel2 Siegel4.commonModelFieldGenerator

variable {g : ℕ} {W : Set (CoordinateFamily g)} {Δ : Subgroup (SubFamily g)}

section AuxLemmas8

variable {M : ℕ}

lemma modularForm_const2 (c : ℂ) : IsRestrictedBoundedForm W Δ M 0 fun _ => c := by
  refine ⟨differentiableOn_const c, fun _ _ _ _ s _ => by simp, ‖c‖, fun τ _ => by simp⟩

lemma modularForm_zero2 (k : ℕ) : IsRestrictedBoundedForm W Δ M k fun _ => 0 := by
  refine ⟨differentiableOn_const 0, fun _ _ _ _ s _ => by simp, 0, fun τ _ => by simp⟩

lemma modularForm_add2 {k : ℕ} {u v : CoordinateFamily g → ℂ} (hu : IsRestrictedBoundedForm W Δ M k u) (hWitness : IsRestrictedBoundedForm W Δ M k v) :
    IsRestrictedBoundedForm W Δ M k fun τ => u τ + v τ := by
  obtain ⟨C₁, hC₁⟩ := hu.bdd
  obtain ⟨C₂, hC₂⟩ := hWitness.bdd
  refine ⟨hu.holomorphic.add hWitness.holomorphic, fun τ hτ τ' hτ' s h => ?_, C₁ + C₂, fun τ hτ => ?_⟩
  · rw [hu.inv τ hτ τ' hτ' s h, hWitness.inv τ hτ τ' hτ' s h]
    ring
  · calc ‖u τ + v τ‖ ≤ ‖u τ‖ + ‖v τ‖ := norm_add_le _ _
      _ ≤ C₁ * ‖thetaConstantAtLevel M τ‖ ^ k + C₂ * ‖thetaConstantAtLevel M τ‖ ^ k := add_le_add (hC₁ τ hτ) (hC₂ τ hτ)
      _ = (C₁ + C₂) * ‖thetaConstantAtLevel M τ‖ ^ k := by ring

lemma modularForm_mul2 {a b : ℕ} {u v : CoordinateFamily g → ℂ} (hu : IsRestrictedBoundedForm W Δ M a u) (hWitness : IsRestrictedBoundedForm W Δ M b v) :
    IsRestrictedBoundedForm W Δ M (a + b) fun τ => u τ * v τ := by
  obtain ⟨C₁, hC₁⟩ := hu.bdd
  obtain ⟨C₂, hC₂⟩ := hWitness.bdd
  refine ⟨hu.holomorphic.mul hWitness.holomorphic, fun τ hτ τ' hτ' s h => ?_, C₁ * C₂, fun τ hτ => ?_⟩
  · rw [hu.inv τ hτ τ' hτ' s h, hWitness.inv τ hτ τ' hτ' s h]
    ring
  · calc ‖u τ * v τ‖ = ‖u τ‖ * ‖v τ‖ := norm_mul _ _
      _ ≤ (C₁ * ‖thetaConstantAtLevel M τ‖ ^ a) * (C₂ * ‖thetaConstantAtLevel M τ‖ ^ b) :=
        mul_le_mul (hC₁ τ hτ) (hC₂ τ hτ) (norm_nonneg _) ((norm_nonneg _).trans (hC₁ τ hτ))
      _ = C₁ * C₂ * ‖thetaConstantAtLevel M τ‖ ^ (a + b) := by ring

end AuxLemmas8

section Line

variable {κ : Type}

def weightedEvaluation2 (b : κ → ℕ) (u : κ → CoordinateFamily g → ℂ) (τ : CoordinateFamily g) : MvPolynomial κ ℂ →ₐ[ℂ] Polynomial ℂ :=
  aeval fun i => Polynomial.C (u i τ) * Polynomial.X ^ b i

lemma weightedEvaluation_eval2 (b : κ → ℕ) (u : κ → CoordinateFamily g → ℂ) (τ : CoordinateFamily g) (P : MvPolynomial κ ℂ) (s : ℂ) :
    (weightedEvaluation2 b u τ P).eval s = eval (fun i => s ^ b i * u i τ) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [weightedEvaluation2]
  | add p q hp hq => rw [map_add, Polynomial.eval_add, hp, hq, map_add]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval_mul, hp, map_mul]
    simp only [weightedEvaluation2, aeval_X, eval_X, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X]
    ring

lemma modularForm_coeff2 {M : ℕ} {b : κ → ℕ} {u : κ → CoordinateFamily g → ℂ}
    (hu : ∀ i, IsRestrictedBoundedForm W Δ M (b i) (u i)) (P : MvPolynomial κ ℂ) (k : ℕ) :
    IsRestrictedBoundedForm W Δ M k fun τ => (weightedEvaluation2 b u τ P).coeff k := by
  induction P using MvPolynomial.induction_on generalizing k with
  | C a =>
    rcases k with _ | k
    · have h : (fun τ => (weightedEvaluation2 b u τ (C a)).coeff 0) = fun _ => a := by
        funext τ
        simp [weightedEvaluation2]
      rw [h]
      exact modularForm_const2 a
    · have h : (fun τ => (weightedEvaluation2 b u τ (C a)).coeff (k + 1)) = fun _ => 0 := by
        funext τ
        simp [weightedEvaluation2]
      rw [h]
      exact modularForm_zero2 _
  | add p q hp hq =>
    simp only [map_add, Polynomial.coeff_add]
    exact modularForm_add2 (hp k) (hq k)
  | mul_X p i hp =>
    have key : ∀ τ, (weightedEvaluation2 b u τ (p * X i)).coeff k =
        if b i ≤ k then (weightedEvaluation2 b u τ p).coeff (k - b i) * u i τ else 0 := by
      intro τ
      have h : weightedEvaluation2 b u τ (p * X i) =
          weightedEvaluation2 b u τ p * Polynomial.X ^ b i * Polynomial.C (u i τ) := by
        rw [map_mul]
        simp only [weightedEvaluation2, aeval_X]
        ring
      rw [h, Polynomial.coeff_mul_C, Polynomial.coeff_mul_X_pow']
      split_ifs <;> simp
    simp_rw [key]
    by_cases h : b i ≤ k
    · simp only [h, ↓reduceIte]
      have := modularForm_mul2 (hp (k - b i)) (hu i)
      rwa [Nat.sub_add_cancel h] at this
    · simp only [h, ↓reduceIte]
      exact modularForm_zero2 k

end Line

end Siegel4.FiniteIndexZilberPink
