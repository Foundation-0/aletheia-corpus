module
public import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.Defs
public import AbcConjecture.NumberFields.SharpDiscriminant.ProductFormula.Statements

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.SharpDiscriminant.RationalSystems
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat AbcNumberFields.SharpDiscriminant.Core

def RelationEval : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∃ F : β → MvPolynomial (α ⊕ β) (WittVector p K),
    (∀ l, (F l).totalDegree ≤ c + 1) ∧ ∀ l, rel p K n den num l = wittEval p K (uni p (fun _ : α ⊕ β => n) K) (F l)

def TaylorSpanDegree : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (T : Jet K n (α ⊕ β) →ₗ[K] Jet K n (α ⊕ β))
  (k θ a : ℕ) (P : Jet K n (α ⊕ β)), RetractionSpec p K n den num T k θ → P ∈ weightedDegreeLE p _ K 1 k →
  (∀ k' : ℕ, spanDeg n k θ a ≤ k' → taylorSpan p K n T θ a P ≤ weightedDegreeLE p _ K 1 k') ∧
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → 0 ≤ γ → P ∈ weightedDegreeLE p _ K τ γ →
    taylorSpan p K n T θ a P ≤ weightedDegreeLE p _ K τ (a * γ + t₀ * ((2 * k + n * k + 1) * θ : ℕ))

def TaylorSpanLocal : Prop := ∀ n k θ a : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
  (T : Jet K n (α ⊕ β) →ₗ[K] Jet K n (α ⊕ β)) (P R : Jet K n (α ⊕ β)) (u₀ : α),
  RelationEval → RationalSystemLocalFacts → AbcNumberFields.SharpDiscriminant.Master.Cancel → 0 < n → 0 < θ → den.totalDegree ≤ k →
  (∀ l, (num l).totalDegree ≤ k) → denBar p K n (β := β) den ≠ 0 → RetractionSpec p K n den num T k θ →
  P ∈ weightedDegreeLE p _ K 1 k → R ∈ weightedDegreeLE p _ K 1 k → Vanishes p K n den num (P - xBar p K n (β := β) u₀ * R) →
  ∀ E k' : ℕ, localExp n k θ a ≤ E → localDeg n k θ a + k * E ≤ k' →
  ∀ X ∈ taylorSpan p K n T θ a P, ∃ B ∈ weightedDegreeLE p _ K 1 k', xBar p K n (β := β) u₀ ^ a * B ∈ weightedDegreeLE p _ K 1 k' ∧
    denBar p K n (β := β) den ^ E * (X - xBar p K n (β := β) u₀ ^ a * B) ∈
      null₀ p K n k' (rel p K n den num) * weightedDegreeLE p _ K 1 k'

def TaylorSpanCancel : Prop := ∀ n k θ a : ℕ, ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (σ : Type) [Fintype σ]
  (e : σ → α) (T : Jet K n (α ⊕ β) →ₗ[K] Jet K n (α ⊕ β)) (P : Jet K n (α ⊕ β)) (Q : Jet K n σ) (γ : ℝ)
  (A : Jet K n α) (j : ℕ), RelationEval → RationalSystemLocalFacts → AbcNumberFields.SharpDiscriminant.Master.Cancel → 0 < n → 0 < θ → Function.Injective e →
  den.totalDegree ≤ k → (∀ l, (num l).totalDegree ≤ k) → denBar p K n (β := β) den ≠ 0 →
  RetractionSpec p K n den num T k θ → P ∈ weightedDegreeLE p _ K 1 k → j ≤ k → Q ∈ dEq p _ K 1 γ → γ ≤ k → A ∈ weightedDegreeLE p _ K 1 k →
  Vanishes p K n den num (denBar p K n den ^ j * pull p K n (fun s => .inl (e s)) Q - pull p K n .inl A * P) →
  ∀ E k₁ k₂ : ℕ, cancelExp n k θ a ≤ E → cancelDeg n k θ a + k * E ≤ k₁ → k₁ ≤ k₂ →
  ∀ I : Mon fun _ : σ => n, deg p 1 I ≤ (θ : ℝ) - 1 →
    denBar p K n (β := β) den ^ E * pull p K n (fun s => .inl (e s)) (D p K I (Q ^ (a + θ))) ∈
      (taylorSpan p K n T θ a P ⊔ null₀ p K n k₂ (rel p K n den num)) * weightedDegreeLE p _ K 1 k₁

def EliminationPad : Prop := ∀ s n k θ a κ : ℕ, ElimAt (s * (n - 1)) ((a + θ) * k) κ → ∀ (p : ℕ) [Fact p.Prime], κ < p →
  ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (σ : Type) [Fintype σ] [Nonempty σ]
  (e : σ → α) (M : Submodule K (Jet K n (α ⊕ β))) (E k₁ k₂ : ℕ) (Q : Jet K n σ) (γ : ℝ),
  0 < n → Fintype.card σ ≤ s → 2 * s * (n - 1) + 1 ≤ θ → Function.Injective e → PullFacts p K n →
  Q ≠ 0 → Q ∈ dEq p _ K 1 γ → γ ≤ k → k₁ + κ ≤ k₂ →
  (∀ I : Mon fun _ : σ => n, deg p 1 I ≤ (θ : ℝ) - 1 →
    denBar p K n (β := β) den ^ E * pull p K n (fun s => .inl (e s)) (D p K I (Q ^ (a + θ))) ∈ M * weightedDegreeLE p _ K 1 k₁) →
  ∃ h : MvPolynomial σ K, h ≠ 0 ∧ h.IsHomogeneous κ ∧
    denBar p K n (β := β) den ^ E * bar p _ K (rename (fun s => Sum.inl (e s)) h) ∈ M * weightedDegreeLE p _ K 1 k₂

end AbcNumberFields.SharpDiscriminant.RationalSystems
