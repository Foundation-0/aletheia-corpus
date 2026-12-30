module
public import AbcConjecture.NumberFields.ThetaHeights.Statements.Basic

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

def thetaTerm (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (u : Fin g → ℝ) : ℂ :=
  exp (Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (u j : ℂ)) +
    2 * Real.pi * I * ((fun j => (u j : ℂ)) ⬝ᵥ z))

def monomialWeight (s : Multiset (Fin g)) (u : Fin g → ℝ) : ℂ :=
  (s.map fun j => (u j : ℂ)).prod

def thetaMoment (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ) (a : Fin g → ℝ) (z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, monomialWeight s (fun j => n j + a j) * thetaTerm τ z fun j => n j + a j

def classMoment (s : Multiset (Fin g)) (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℝ)
    (z : Fin g → ℂ) : ℂ :=
  ∑' k : Fin g → ℤ, monomialWeight s (fun j => u j + M * k j) * thetaTerm τ z fun j => u j + M * k j

def levelMoment (s : Multiset (Fin g)) (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (c : Characteristic g M) : ℂ :=
  thetaMoment s τ (fun j => ((c.1 j : ℕ) : ℝ) / M) fun j => z j + ((c.2 j : ℕ) : ℂ) / M

def imTrace (τ : Matrix (Fin g) (Fin g) ℂ) : ℝ := ∑ j, (τ j j).im

def SiegelSet (c : ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  Siegel τ ∧ (∀ x : Fin g → ℝ, c * ∑ j, (τ j j).im * x j ^ 2 ≤ x ⬝ᵥ τ.map Complex.im *ᵥ x) ∧
    (∀ j, c ≤ (τ j j).im) ∧ ∀ i j, c * |(τ i j).im| ≤ (τ i i).im

def InQuarterClass {M : ℕ} (c : Characteristic g M) (s : Characteristic g 2) : Prop :=
  ∀ j, (c.1 j : ℕ) % (M / 2) = s.1 j * (M / 4) ∧ (c.2 j : ℕ) % (M / 2) = s.2 j * (M / 4)

def IsTransversal {M : ℕ} (σ : Characteristic g 2 → Characteristic g M) : Prop :=
  ∀ s, InQuarterClass (σ s) s

def transversalProduct (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Characteristic g 2 → Characteristic g M) : ℂ :=
  ∏ s, thetaConstant M τ (σ s)

end AbcNumberFields.ThetaHeights
