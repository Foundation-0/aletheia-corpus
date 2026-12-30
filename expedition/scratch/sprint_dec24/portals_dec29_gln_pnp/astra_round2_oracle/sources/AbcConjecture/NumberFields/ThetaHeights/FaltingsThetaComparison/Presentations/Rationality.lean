module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.NormalizedForm
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.BracketIntegral
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ZeroSets.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

def biconeScaled (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂ) :
    Characteristic g M ⊕ Characteristic g M → ℂ :=
  Sum.elim (s • thetaVector M τ) (t • fun c => thetaFunction M τ z c)

open Classical in
def biconeWronskian (M : ℕ) (I : Option (Fin g) → Characteristic g M)
    (x : Characteristic g M ⊕ Characteristic g M → ℂ) : ℂ :=
  if h : ∃ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ,
      Siegel p.1 ∧ x = biconeScaled M p.1 p.2.1 p.2.2.1 p.2.2.2 then
    h.choose.2.2.1 ^ 2 * h.choose.2.2.2 ^ (g + 1) *
      (zJacobian M h.choose.1 h.choose.2.1 I / (2 * Real.pi * Complex.I) ^ g)
  else 0

def biconeGoodSet (g M : ℕ) : Set (Characteristic g M ⊕ Characteristic g M → ℂ) :=
  {x | x ∈ zeroLocus ℂ (thetaBiconeIdeal g M) ∧
    (∃ T : Finset (Characteristic g M), IsQuarterTransversal M T ∧
      eval (fun c => x (Sum.inl c)) (chiProduct T) ≠ 0) ∧ ∃ c, x (Sum.inr c) ≠ 0}

def WronskianSingleValued : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (I : Option (Fin g) → Characteristic g M) (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
      (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), Siegel τ₁ → Siegel τ₂ →
      biconeScaled M τ₁ z₁ s₁ t₁ = biconeScaled M τ₂ z₂ s₂ t₂ →
      s₁ ^ 2 * t₁ ^ (g + 1) * zJacobian M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * zJacobian M τ₂ z₂ I

def WronskianContinuousOnBicone : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ I : Option (Fin g) → Characteristic g M,
      ContinuousOn (biconeWronskian M I) (biconeGoodSet g M)

def GraphPresentationAtPoint : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), Siegel τ →
      (∃ c, thetaFunction M τ z₀ c ≠ 0) →
      ∃ (d : ℕ) (𝒢 : GraphData (Characteristic g M ⊕ Characteristic g M) d)
        (h : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ),
        𝒢.IsPresentation (thetaBiconeIdeal g M) h ∧
        (∀ x ∈ zeroLocus ℂ (thetaBiconeIdeal g M), eval x h ≠ 0 → x ∈ biconeGoodSet g M) ∧
        eval (𝒢.coords (biconeValue M τ z₀)) 𝒢.disc ≠ 0

def ContinuousRootRational : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : GraphData ι d), P.IsPrime → 𝒢.IsPresentation P h →
    ∀ (q : Polynomial (MvPolynomial ι ℂ)) (w : (ι → ℂ) → ℂ), q.Monic →
      (∀ x ∈ zeroLocus ℂ P, eval (𝒢.coords x) 𝒢.disc ≠ 0 →
        (q.map (MvPolynomial.eval x)).eval (w x) = 0) →
      ContinuousOn w {x | x ∈ zeroLocus ℂ P ∧ eval (𝒢.coords x) 𝒢.disc ≠ 0} →
      ∃ A B : MvPolynomial ι ℂ, B ∉ P ∧ ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coords x) 𝒢.disc ≠ 0 →
        eval x B * w x = eval x A

def DiscriminantDenominator : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : GraphData ι d), P.IsPrime → 𝒢.IsPresentation P h →
    ∀ (q : Polynomial (MvPolynomial ι ℂ)) (w : (ι → ℂ) → ℂ) (A B : MvPolynomial ι ℂ), q.Monic →
      (∀ x ∈ zeroLocus ℂ P, eval (𝒢.coords x) 𝒢.disc ≠ 0 →
        (q.map (MvPolynomial.eval x)).eval (w x) = 0) → B ∉ P →
      (∀ x ∈ zeroLocus ℂ P, eval (𝒢.coords x) 𝒢.disc ≠ 0 → eval x B * w x = eval x A) →
      ∃ (A' : MvPolynomial ι ℂ) (k : ℕ), ∀ x ∈ zeroLocus ℂ P, eval (𝒢.coords x) 𝒢.disc ≠ 0 →
        eval x B ≠ 0 → eval (𝒢.coords x) 𝒢.disc ^ k * w x = eval x A'

def ZeroLocusClosureOffPolynomial : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : GraphData ι d) (B : MvPolynomial ι ℂ), P.IsPrime → 𝒢.IsPresentation P h → B ∉ P →
      zeroLocus ℂ P ⊆ closure {x | x ∈ zeroLocus ℂ P ∧ eval (𝒢.coords x) 𝒢.disc ≠ 0 ∧ eval x B ≠ 0}

def BiconeIdealPrime : Prop :=
  ∀ g M : ℕ, 0 < M → (thetaBiconeIdeal g M).IsPrime

def CanonicalFunctionRationalOf : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → FibreJacobianIntegral g M) →
    WronskianSingleValued → WronskianContinuousOnBicone → GraphPresentationAtPoint →
    ContinuousRootRational → DiscriminantDenominator → BiconeIdealPrime → ThetaFunctionNotZero →
    ThetaAnalytic → ZeroLocusClosureOffPolynomial → ThetaChiNonvanishing → CanonicalFunctionRational

end AbcNumberFields.ThetaHeights
