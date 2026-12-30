import Mathlib
import AbelianVarieties.IsogenyEstimate.Statement

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ZilberPinkModularCurves

open UpperHalfPlane ModularForm

noncomputable section

abbrev Qb : Type := algebraicClosure ℚ ℂ

def modularJ (τ : ℍ) : ℂ := E₄ τ ^ 3 / discriminant τ

def ModRel (N : ℕ) (x y : ℂ) : Prop :=
  ∃ τ τ' : ℍ, (τ' : ℂ) = (N : ℂ) * (τ : ℂ) ∧ x = modularJ τ ∧ y = modularJ τ'

def IsCMValue (x : ℂ) : Prop :=
  ∃ (τ : ℍ) (a b c : ℤ), a ≠ 0 ∧ (a : ℂ) * (τ : ℂ) ^ 2 + (b : ℂ) * (τ : ℂ) + (c : ℂ) = 0 ∧ x = modularJ τ

def IsSpecialPair {n : ℕ} (x : Fin n → ℂ) (i k : Fin n) : Prop :=
  if i = k then IsCMValue (x i) else ∃ N : ℕ, ModRel N (x i) (x k)

def ZeroLocusPoints {K : Type} [Field K] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) : Set (Fin n → K) :=
  {x | ∀ F ∈ p, MvPolynomial.eval x F = 0}

def ComplexZeroSet {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) :
    Set (Fin n → ℂ) :=
  {x | ∀ F ∈ p, MvPolynomial.aeval x F = 0}

def NotSpecial {K : Type} [Field K] [Algebra K ℂ] {n : ℕ} (p : Ideal (MvPolynomial (Fin n) K)) :
    Prop :=
  (∀ (i : Fin n) (c : ℂ), IsCMValue c → ∃ x ∈ ZeroLocusPoints p, algebraMap K ℂ (x i) ≠ c) ∧
    ∀ (i k : Fin n) (N : ℕ), i ≠ k →
      ∃ x ∈ ZeroLocusPoints p, ¬ ModRel N (algebraMap K ℂ (x i)) (algebraMap K ℂ (x k))

def ZilberPinkModularCurves₂ : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimate.AbcPoly A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) = 1 → NotSpecial p →
        {x | x ∈ ComplexZeroSet p ∧ ∃ i k i' k' : Fin n,
          s(i, k) ≠ s(i', k') ∧ IsSpecialPair x i k ∧ IsSpecialPair x i' k'}.Finite

def AbcImpliesAndreOortForCurves : Prop :=
  ∀ (A : ℝ) (B : ℕ), 1 ≤ A → IsogenyEstimate.AbcPoly A B →
    ∀ (K : Type) [Field K] [IsAlgClosed K] [Algebra K ℂ] (n : ℕ)
      (p : Ideal (MvPolynomial (Fin n) K)), p.IsPrime →
      ringKrullDim (MvPolynomial (Fin n) K ⧸ p) = 1 →
        {x | x ∈ ComplexZeroSet p ∧ ∀ i : Fin n, IsCMValue (x i)}.Infinite →
          ∀ i k : Fin n, (∃ x ∈ ComplexZeroSet p, ∃ y ∈ ComplexZeroSet p, x i ≠ y i) → (∃ x ∈ ComplexZeroSet p, ∃ y ∈ ComplexZeroSet p, x k ≠ y k) →
            ∃ N : ℕ, ∀ x ∈ ComplexZeroSet p, ModRel N (x i) (x k)

theorem jInvariant_mul_discriminant (τ : ℍ) : modularJ τ * discriminant τ = E₄ τ ^ 3 := by
  unfold modularJ
  exact div_mul_cancel₀ _ (discriminant_ne_zero τ)

theorem isCMValue_modularJ_I : IsCMValue (modularJ UpperHalfPlane.I) :=
  ⟨UpperHalfPlane.I, 1, 0, 1, one_ne_zero, by simp, rfl⟩

theorem modRel_one (τ : ℍ) : ModRel 1 (modularJ τ) (modularJ τ) :=
  ⟨τ, τ, by simp, rfl, rfl⟩

theorem not_modRel_zero (x y : ℂ) : ¬ ModRel 0 x y := by
  rintro ⟨τ, τ', h, -, -⟩
  have := τ'.im_pos
  have h2 : (τ' : ℂ).im = 0 := by rw [h]; simp
  rw [UpperHalfPlane.coe_im] at h2
  linarith

theorem hyp_line (K : Type) [Field K] [Algebra K ℂ] :
    (⊥ : Ideal (MvPolynomial (Fin 1) K)).IsPrime ∧
      ringKrullDim (MvPolynomial (Fin 1) K ⧸ (⊥ : Ideal (MvPolynomial (Fin 1) K))) = 1 ∧
        NotSpecial (⊥ : Ideal (MvPolynomial (Fin 1) K)) := by
  refine ⟨Ideal.isPrime_bot, ?_, ?_, ?_⟩
  · rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _),
      ringKrullDim_eq_of_ringEquiv (MvPolynomial.uniqueAlgEquiv K (Fin 1)).toRingEquiv]
    exact IsPrincipalIdealRing.ringKrullDim_eq_one _ (Polynomial.not_isField K)
  · intro i c _
    have hV : ∀ x : Fin 1 → K, x ∈ ZeroLocusPoints (⊥ : Ideal (MvPolynomial (Fin 1) K)) := by
      intro x F hF
      rw [Ideal.mem_bot] at hF
      simp [hF]
    by_cases hc : c = 0
    · exact ⟨fun _ => 1, hV _, by simp [hc]⟩
    · exact ⟨fun _ => 0, hV _, by intro h; apply hc; rw [← h]; simp⟩
  · intro i k _ h
    exact absurd (Subsingleton.elim i k) h

end

end ZilberPinkModularCurves
