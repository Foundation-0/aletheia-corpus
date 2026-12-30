module

public import AbcConjecture.Foundations.JetTheory.Level
public import AbcConjecture.Foundations.JetTheory.GradedAlongPoint

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard
variable {p : ℕ} [Fact p.Prime] {W : ResData p}

def XiV (W : ResData p) (n : ℕ) {σ : Type} [Fintype σ] (E : σ → NameSampleSpace → ZMod (p ^ n)) : W.M.F :=
  finsetBoxSum Finset.univ fun α => ResidueFiltrationSum W n (E α)
def lin {R σ : Type} [CommRing R] [Fintype σ] (a : σ → R) (E : σ → NameSampleSpace → R) : NameSampleSpace → R := fun ω => ∑ α, a α * E α ω
def digitOfLinearForm {n : ℕ} {σ : Type} [Fintype σ] (i : ℕ) (a : σ → ZMod (p ^ n)) (E : σ → NameSampleSpace → ZMod (p ^ n)) : NameSampleSpace → ZMod p :=
  lin (fun α => dig p 0 (a α)) fun α => dig p i ∘ E α
def lab {n : ℕ} (q y : UniformVariablePoint W n) (E₁ E₂ : NameSampleSpace → ZMod (p ^ n)) (s : OnePoint (ZMod p)) : W.M.F :=
  q (planeLine E₁ E₂ s) ⊞₂ y (colineVar E₁ E₂ s)
def DigitModelSum (D : Digits W) (η l : ℝ) (j : ℕ) (E₁ E₂ : NameSampleSpace → ZMod (p ^ (j + 1))) : W.M.F :=
  (LevelAuxiliaryPoint D η l j).up (j + 1) E₁ ⊞₂ (LevelAuxiliaryPoint D η l j).up (j + 1) E₂
def digitModelCurve (D : Digits W) (η l : ℝ) (j : ℕ) (γ : ℝ → ℝ≥0) (C : Finset (OnePoint (ZMod p)))
    (E₁ E₂ : NameSampleSpace → ZMod (p ^ (j + 1))) (s : OnePoint (ZMod p)) : W.M.F :=
  hR p C (fun v => D.band (γ * (1 - windowIndicator η l)) (planeLine (dig p 0 ∘ E₁) (dig p 0 ∘ E₂) v)) s ⊞₂
    hR p C (fun v => D.band (γ * windowIndicator η l) (planeLine (dig p j ∘ E₁) (dig p j ∘ E₂) v)) s

end AbcFoundations.JetTheory
