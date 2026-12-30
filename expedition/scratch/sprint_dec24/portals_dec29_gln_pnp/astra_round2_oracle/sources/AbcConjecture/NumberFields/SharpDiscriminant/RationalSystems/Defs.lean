module
public import AbcConjecture.NumberFields.SharpDiscriminant.Statements.RationalSystems

@[expose] public section

open scoped BigOperators
noncomputable section
namespace AbcNumberFields.SharpDiscriminant.RationalSystems
open AbcFoundations AbcFoundations.WittJets.WittPolynomials MvPolynomial AbcNumberFields.SharpDiscriminant.Rat

def invClear {p : ℕ} [Fact p.Prime] {S : Type} [CommRing S] (n : ℕ) (D : WittVector p S) : WittVector p S :=
  ∑ k ∈ Finset.range n, (-1) ^ k * WittVector.teichmuller p (D.coeff 0) ^ (n - 1 - k) *
    (D - WittVector.teichmuller p (D.coeff 0)) ^ k

def levelWeight (p : ℕ) {ι : Type} {dep : ι → ℕ} (I : Mon dep) : ℕ := Finsupp.weight (fun v : Var dep => p ^ v.1.2) I

def atMost (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (b : ℝ) : Finset (Mon dep) :=
  (finite_deg_le (p := p) (dep := dep) b).toFinset

def lowSet (p : ℕ) [Fact p.Prime] {ι : Type} [Finite ι] (dep : ι → ℕ) (t : ℝ) : Finset (Mon dep) :=
  (atMost p dep t).filter fun I => deg p 1 I < t

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def clearDen {ζ : Type} (k : ℕ) (R : Jet K n ζ) : Jet K n (Option ζ) :=
  ∑ a ∈ R.support, R.coeff a • ((uni p (fun _ : Option ζ => n) K none).coeff 0 ^ (n * (p ^ (n - 1) * k - levelWeight p a)) *
    ev K _ (fun w => uni p (fun _ : Option ζ => n) K (some w) * invClear n (uni p (fun _ : Option ζ => n) K none))
      (monomial a 1))

end

section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ)

def taylorSpan {ι : Type} (T : Jet K n ι →ₗ[K] Jet K n ι) (θ a : ℕ) (P : Jet K n ι) : Submodule K (Jet K n ι) :=
  Submodule.span K {x | ∃ I : Mon fun _ : ι => n, deg p 1 I ≤ (θ : ℝ) - 1 ∧ x = D p K I (T (P ^ (a + θ)))}

variable {α β : Type} (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))

structure RetractionSpec (T : Jet K n (α ⊕ β) →ₗ[K] Jet K n (α ⊕ β)) (c θ : ℕ) : Prop where
  pull : ∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A
  one : T 1 = denBar p K n (β := β) den ^ (n * θ)
  deg : ∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ weightedDegreeLE p _ K τ γ →
    T A ∈ weightedDegreeLE p _ K τ (γ + t₀ * ((n * c + c + 1) * θ : ℕ))
  thick : ∀ (b : ℕ) A, θ ≤ b → A ∈ weightedDegreeLE p _ K 1 b → Vanishes p K n den num A →
    denBar p K n (β := β) den ^ (n * (b - θ)) * T A ∈ thick p K n θ b (rel p K n den num) * weightedDegreeLE p _ K 1 (b + n * c * b : ℕ)
end

def stepOrder (s n : ℕ) : ℕ := 2 * s * (n - 1) + 1

def localExp (n k θ a : ℕ) : ℕ := n * ((a + θ) * (k + 1)) * θ

def localDeg (n k θ a : ℕ) : ℕ :=
  (k + 2) * ((a + θ) * (k + 1) * (n * k + 1)) + a + (a + θ) * k + (n * k + k + 2) * θ

def cancelExp (n k θ a : ℕ) : ℕ := (n + 1) * ((a + θ) * (k * k + 2 * k + 1)) * θ

def cancelDeg (n k θ a : ℕ) : ℕ := (k + 2) * (2 * n * k + 2) * ((a + θ) * (k * k + 2 * k + 1))

def spanDeg (n k θ a : ℕ) : ℕ := (a + θ) * k + (n * k + k + 1) * θ

def ElimAt (S N₁ κ : ℕ) : Prop := ∀ (p : ℕ) [Fact p.Prime], κ < p →
    ∀ (K : Type) [Field K] [CharP K p] [Infinite K] (ι : Type) [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)
      (Q : O K dep) (γ : ℝ), (∀ l, 1 ≤ dep l) → ∑ l, (dep l - 1) ≤ S → Q ≠ 0 → Q ∈ dEq p dep K 1 γ → γ ≤ N₁ →
      ∃ (h : MvPolynomial ι K) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ κ ∧ bar p dep K h ∈ DerivativeIdeal₂ p (2 * S) Q

end AbcNumberFields.SharpDiscriminant.RationalSystems
