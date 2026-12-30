module
public import Mathlib

@[expose] public section

namespace GaussHyp

open NumberField Height MvPolynomial Module

def Small {ι B : Type} [DecidableEq B] (β : ι → B) (n : ℕ) (G : MvPolynomial ι ℤ) : Prop :=
  (∃ k : B → ℕ, G.IsWeightedHomogeneous (fun l => Pi.single (β l) 1) k) ∧ G.totalDegree ≤ n ∧
    ∀ α, (G.coeff α).natAbs ≤ n

noncomputable def blockHeight {ι B F : Type} [Field F] [NumberField F] (β : ι → B) (x : ι → F) (b : B) : ℝ :=
  logHeight fun l : {l // β l = b} => x l

def GaussWith (e : ℕ → ℕ) (C : ℕ → ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (σ ν B : Type) [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] [Fintype B] [DecidableEq B]
    (β : σ ⊕ ν → B) (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ), Fintype.card (σ ⊕ ν) ≤ n → (∀ i, Small β n (ρ i)) →
    ∀ (F : Type) [Field F] [NumberField F] (x : σ ⊕ ν → F) (v : σ → σ ⊕ ν → F), (∀ i, aeval x (ρ i) = 0) →
      (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0 →
      (∀ s t, v s (.inl t) = if s = t then 1 else 0) → (∀ s i, ∑ l, v s l * aeval x (pderiv l (ρ i)) = 0) →
      (∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ Small (β ∘ .inl) (e n) H ∧ aeval (x ∘ .inl) H = 0) ∨
        logHeight (fun I : {I : σ → σ ⊕ ν // β ∘ I = β ∘ .inl} => (Matrix.of fun s t => v s (I.1 t)).det) ≤
          ∑ s, blockHeight β x (β (.inl s)) + (1 / (n + 1) : ℝ) * ∑ b, blockHeight β x b +
            C n (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def Gauss : Prop := ∃ e C, GaussWith e C

def GaussEff : Prop := ∃ e C, Computable e ∧ Computable₂ C ∧ GaussWith e C

end GaussHyp
