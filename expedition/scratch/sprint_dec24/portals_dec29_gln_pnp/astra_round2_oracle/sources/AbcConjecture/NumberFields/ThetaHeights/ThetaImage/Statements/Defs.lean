module
public import AbcConjecture.NumberFields.ThetaHeights.Statements.Basic

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial

variable {g : ℕ}

def levelTheta (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℤ) (z : Fin g → ℂ) : ℂ :=
  ∑' n : Fin g → ℤ, let w : Fin g → ℂ := fun j => n j + (u j : ℂ) / a
    exp (Real.pi * I * a * (w ⬝ᵥ τ *ᵥ w) + 2 * Real.pi * I * a * (w ⬝ᵥ z))

def intVector (m : Fin g → ℤ) : Fin g → ℂ := fun j => (m j : ℂ)

def IsLevelTheta (a : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (f : (Fin g → ℂ) → ℂ) : Prop :=
  Differentiable ℂ f ∧ ∀ (m : Fin g → ℤ) (z : Fin g → ℂ),
    f (z + intVector m) = f z ∧
      f (z + τ *ᵥ intVector m) =
        exp (-(Real.pi * I * a * (intVector m ⬝ᵥ τ *ᵥ intVector m)) -
          2 * Real.pi * I * a * (intVector m ⬝ᵥ z)) * f z

def productSpan (a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) : Submodule ℂ ((Fin g → ℂ) → ℂ) :=
  Submodule.span ℂ {F | ∃ f h, IsLevelTheta a τ f ∧ IsLevelTheta b τ h ∧ F = f * h}

def productCoeff (a b : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (u v d : Fin g → ℤ) : ℂ :=
  let w : Fin g → ℂ := fun j => d j + (u j : ℂ) / a - (v j : ℂ) / b
  exp (Real.pi * I * ((a * b : ℕ) : ℂ) / ((a + b : ℕ) : ℂ) * (w ⬝ᵥ τ *ᵥ w))

def symplecticNumerator (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₁₁.map (Int.cast : ℤ → ℂ) * τ + γ.toBlocks₁₂.map (Int.cast : ℤ → ℂ)

def symplecticDenominator (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  γ.toBlocks₂₁.map (Int.cast : ℤ → ℂ) * τ + γ.toBlocks₂₂.map (Int.cast : ℤ → ℂ)

def symplecticAction (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  symplecticNumerator γ τ * (symplecticDenominator γ τ)⁻¹

def IsReducedPoint (c : ℝ) (τ : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  (∀ i, c ≤ (τ i i).im) ∧ (∀ i j, c * |(τ i j).im| ≤ min (τ i i).im (τ j j).im) ∧
    (∀ m : Fin g → ℝ, c * ∑ i, (τ i i).im * m i ^ 2 ≤ m ⬝ᵥ τ.map Complex.im *ᵥ m) ∧
      ∀ i j, |(τ i j).re| ≤ 1 / 2

def siegelChart (τ : Matrix (Fin g) (Fin g) ℂ) (t : SiegelIndex g → ℂ) : Matrix (Fin g) (Fin g) ℂ :=
  τ + ∑ p, t p • siegelDirection p

def thetaVector (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) : Characteristic g M → ℂ :=
  fun c => thetaConstant M τ c

def thetaCone (g M : ℕ) : Set (Characteristic g M → ℂ) :=
  {x | ∃ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ ∧ ∃ s : ℂ, x = s • thetaVector M τ}

def thetaConeIdeal (g M : ℕ) : Ideal (MvPolynomial (Characteristic g M) ℂ) :=
  vanishingIdeal ℂ (thetaCone g M)

def IsQuarter (M : ℕ) (c : Characteristic g M) : Prop :=
  ∀ j, M ∣ 4 * (c.1 j : ℕ) ∧ M ∣ 4 * (c.2 j : ℕ)

def quarterClass (M : ℕ) (c : Characteristic g M) : (Fin g → ℕ) × (Fin g → ℕ) :=
  (fun j => 4 * (c.1 j : ℕ) / M % 2, fun j => 4 * (c.2 j : ℕ) / M % 2)

def IsQuarterTransversal (M : ℕ) (T : Finset (Characteristic g M)) : Prop :=
  (∀ c ∈ T, IsQuarter M c) ∧
    Set.BijOn (quarterClass M) (T : Set (Characteristic g M)) {e | ∀ j, e.1 j < 2 ∧ e.2 j < 2}

def chiProduct {M : ℕ} (T : Finset (Characteristic g M)) : MvPolynomial (Characteristic g M) ℂ :=
  ∏ c ∈ T, X c

def evalPair {d : ℕ} (F : Polynomial (MvPolynomial (Fin d) ℂ)) (s : Fin d → ℂ) (y : ℂ) : ℂ :=
  (F.map (MvPolynomial.eval s)).eval y

structure GraphData (ι : Type) (d : ℕ) where
  coord : Fin d → MvPolynomial ι ℂ
  sep : MvPolynomial ι ℂ
  eqn : Polynomial (MvPolynomial (Fin d) ℂ)
  disc : MvPolynomial (Fin d) ℂ
  numer : ι → Polynomial (MvPolynomial (Fin d) ℂ)

namespace GraphData

variable {ι : Type} {d : ℕ} (𝒢 : GraphData ι d)

def coords (x : ι → ℂ) : Fin d → ℂ := fun j => eval x (𝒢.coord j)

def IsPresentation (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) : Prop :=
  𝒢.eqn.Monic ∧ Irreducible 𝒢.eqn ∧ 𝒢.disc ≠ 0 ∧
    (∀ R : MvPolynomial (Fin d) ℂ, R ≠ 0 → aeval 𝒢.coord R ∉ P) ∧
    (∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, evalPair E (𝒢.coords x) (x i) = 0) ∧
    (∀ x ∈ zeroLocus ℂ P, evalPair 𝒢.eqn (𝒢.coords x) (eval x 𝒢.sep) = 0) ∧
    (∀ x ∈ zeroLocus ℂ P, eval (𝒢.coords x) 𝒢.disc ≠ 0 → eval x h ≠ 0 ∧
      ∀ i, eval (𝒢.coords x) 𝒢.disc * x i = evalPair (𝒢.numer i) (𝒢.coords x) (eval x 𝒢.sep)) ∧
    (∀ (s : Fin d → ℂ) (y : ℂ), eval s 𝒢.disc ≠ 0 → evalPair 𝒢.eqn s y = 0 →
      ∃ x ∈ zeroLocus ℂ P, 𝒢.coords x = s ∧ eval x 𝒢.sep = y) ∧
    ∀ s : Fin d → ℂ, eval s 𝒢.disc ≠ 0 → (𝒢.eqn.map (MvPolynomial.eval s)).Separable

end GraphData

end AbcNumberFields.ThetaHeights
