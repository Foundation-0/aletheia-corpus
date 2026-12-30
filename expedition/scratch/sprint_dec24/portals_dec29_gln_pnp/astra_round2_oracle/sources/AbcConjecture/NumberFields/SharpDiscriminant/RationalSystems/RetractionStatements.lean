module
public import AbcConjecture.NumberFields.SharpDiscriminant.RationalSystems.Truncation

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.SharpDiscriminant.RationalSystems
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat AbcNumberFields.SharpDiscriminant.Core

def InvClearEqn : Prop := ∀ (p : ℕ) [Fact p.Prime] (S : Type) [CommRing S] [CharP S p] (n : ℕ) (D : WittVector p S),
  Eqn n (D * invClear n D) (WittVector.teichmuller p (D.coeff 0) ^ n)

def InvClearDegree : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (ι : Type) (ω : ι → ℝ) (γ : ℝ) (D : WittVector p (Jet K n ι)),
  (∀ j < n, D.coeff j ∈ weightedDegreeLE p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (invClear n D).coeff j ∈ weightedDegreeLE p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    (-invClear n D).coeff j ∈ weightedDegreeLE p _ K ω (((n : ℝ) - 1) * γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def RelationDegree : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ) (τ : α ⊕ β → ℝ) (t₀ : ℝ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → ∀ j < n,
    (denWitt p K n (β := β) den).coeff j ∈ weightedDegreeLE p _ K τ (t₀ * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n)) ∧
    ∀ l, (rel p K n den num l).coeff j ∈ weightedDegreeLE p _ K τ (t₀ * (c + 1) * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def WittProductIso : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (ι κ : Type) (r : Pt p κ (Jet K n ι)) (i : κ)
  (Z : WittVector p (Jet K n ι)) (ω : ι → ℝ) (γ : ℝ), (∀ j < n, Z.coeff j ∈ weightedDegreeLE p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))) →
  ∀ j < n, (r i * Z).coeff j ∈ relSpan p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) r * weightedDegreeLE p _ K ω (γ * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def CorrectionRel : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type)
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c : ℕ),
  den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) → ∀ l, ∀ j < n,
    (correction p K n den num (.inr l)).coeff j ∈
      relSpan p K n ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n) (rel p K n den num) * weightedDegreeLE p _ K 1 (((n : ℝ) - 1) * c * ((p : ℝ) ^ (j + 1) / (p : ℝ) ^ n))

def CorrectionRelOf : Prop := InvClearDegree → RelationDegree → WittProductIso → CorrectionRel

def CleanTaylor : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (b : ℕ) (A : Jet K n (α ⊕ β)),
  0 < n → denBar p K n (β := β) den ≠ 0 → A ∈ weightedDegreeLE p _ K 1 b → Vanishes p K n den num A →
  ∑ I ∈ atMost p (fun _ : α ⊕ β => n) b, D p K I A * ((denWitt p K n (β := β) den).coeff 0 ^
    (n * (p ^ (n - 1) * b - levelWeight p I)) * ev K _ (correction p K n den num) (monomial I 1)) = 0

def CleanTaylorOf : Prop := InvClearEqn → CleanTaylor

def RetractionPull : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ) (N : Jet K n α) (A : Jet K n (α ⊕ β)),
  retraction p K n den num t (pull p K n .inl N * A) = pull p K n .inl N * retraction p K n den num t A

def RetractionOne : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (t : ℕ), 0 < n → 0 < t →
  retraction p K n den num t 1 = denBar p K n (β := β) den ^ (n * t)

def RetractionDegree : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ), 0 < n → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) (A : Jet K n (α ⊕ β)), 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ weightedDegreeLE p _ K τ γ →
    retraction p K n den num t A ∈ weightedDegreeLE p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))

def RetractionDegreeOf : Prop := InvClearDegree → RelationDegree → RetractionDegree

def RetractionRelationWeight : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) (α β : Type) [Fintype α] [Fintype β]
  (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K)) (c t : ℕ), 0 < n → 0 < t → den.totalDegree ≤ c →
  (∀ l, (num l).totalDegree ≤ c) → denBar p K n (β := β) den ≠ 0 →
  ∀ (b : ℕ) (A : Jet K n (α ⊕ β)), t ≤ b → A ∈ weightedDegreeLE p _ K 1 b → Vanishes p K n den num A →
    denBar p K n (β := β) den ^ (n * (b - t)) * retraction p K n den num t A ∈
      thick p K n t b (rel p K n den num) * weightedDegreeLE p _ K 1 (b + n * c * b : ℕ)

def RetractionRelationWeightOf : Prop := CleanTaylor → CorrectionRel → RelationDegree → RetractionRelationWeight

end AbcNumberFields.SharpDiscriminant.RationalSystems
