module
public import AbcConjecture.NumberFields.ThetaHeights.Statements.Basic

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial Filter Topology

variable {g : ℕ}

def siegelDomain (g : ℕ) : Set (Matrix (Fin g) (Fin g) ℂ) :=
  {τ | ((τ + τᵀ).map Complex.im).PosDef}

def thetaShift {M : ℕ} (c : Characteristic g M) (n : Fin g → ℤ) : Fin g → ℂ :=
  fun j => (n j : ℂ) + ((c.1 j : ℕ) : ℂ) / M

def weightedThetaTerm (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : Characteristic g M) (n : Fin g → ℤ) : ℂ :=
  eval (thetaShift c n) P * exp (Real.pi * I * (thetaShift c n ⬝ᵥ τ *ᵥ thetaShift c n) +
    2 * Real.pi * I * (thetaShift c n ⬝ᵥ fun j => ((c.2 j : ℕ) : ℂ) / M))

def weightedThetaSeries (M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (c : Characteristic g M) : ℂ :=
  ∑' n : Fin g → ℤ, weightedThetaTerm M P τ c n

def quadraticWeight (D : Matrix (Fin g) (Fin g) ℂ) : MvPolynomial (Fin g) ℂ :=
  C (Real.pi * I) * ∑ i, ∑ j, C (D i j) * X i * X j

def SiegelHolomorphic (F : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∀ τ ∈ siegelDomain g, ∀ D : Matrix (Fin g) (Fin g) ℂ,
    DifferentiableAt ℂ (fun t : ℂ => F (τ + t • D)) 0

def ThetaMomentSummable : Prop :=
  ∀ (g M : ℕ) (P : MvPolynomial (Fin g) ℂ) (τ₀ : Matrix (Fin g) (Fin g) ℂ),
    τ₀ ∈ siegelDomain g → ∃ U ∈ 𝓝 τ₀, ∃ b : (Fin g → ℤ) → ℝ, Summable b ∧
      ∀ τ ∈ U, ∀ (c : Characteristic g M) (n : Fin g → ℤ), ‖weightedThetaTerm M P τ c n‖ ≤ b n

def ThetaMomentRegular : Prop :=
  ∀ (g M : ℕ) (P : MvPolynomial (Fin g) ℂ) (c : Characteristic g M),
    SiegelHolomorphic (fun τ => weightedThetaSeries M P τ c) ∧
    ContinuousOn (fun τ => weightedThetaSeries M P τ c) (siegelDomain g) ∧
    DifferentiableOn ℂ (fun τ : Fin g → Fin g → ℂ => weightedThetaSeries M P (Matrix.of τ) c)
      {τ | Matrix.of τ ∈ siegelDomain g} ∧
    ∀ τ ∈ siegelDomain g, ∀ D : Matrix (Fin g) (Fin g) ℂ,
      HasDerivAt (fun t : ℂ => weightedThetaSeries M P (τ + t • D) c)
        (weightedThetaSeries M (P * quadraticWeight D) τ c) 0

def ThetaDerivMoment : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (c : Characteristic g M),
    thetaConstant M τ c = weightedThetaSeries M 1 τ c ∧
      (τ ∈ siegelDomain g → ∀ p : SiegelIndex g,
        thetaConstantDeriv M τ c p = weightedThetaSeries M (X p.1.1 * X p.1.2) τ c)

def SiegelHolomorphicPolynomial : Prop :=
  ∀ (g : ℕ) (σ : Type) (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ),
    (∀ s, SiegelHolomorphic (F s) ∧ ContinuousOn (F s) (siegelDomain g)) →
    ∀ P : MvPolynomial σ ℂ, SiegelHolomorphic (fun τ => aeval (fun s => F s τ) P) ∧
      ContinuousOn (fun τ => aeval (fun s => F s τ) P) (siegelDomain g)

def GeneratorsRegular : Prop :=
  ∀ g M : ℕ, (∀ c : Characteristic g M, SiegelHolomorphic (fun τ => thetaConstant M τ c) ∧
      ContinuousOn (fun τ => thetaConstant M τ c) (siegelDomain g)) ∧
    ∀ f : Frame g M, SiegelHolomorphic (fun τ => frameJacobian M τ f) ∧
      ContinuousOn (fun τ => frameJacobian M τ f) (siegelDomain g)

def SiegelIdentity : Prop :=
  ∀ (g : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ), SiegelHolomorphic F →
    ∀ τ₀, Siegel τ₀ → (∀ᶠ τ in 𝓝[{τ | Siegel τ}] τ₀, F τ = 0) → ∀ τ, Siegel τ → F τ = 0

def SiegelComplementPreconnected : Prop :=
  ∀ (g : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ), SiegelHolomorphic F →
    ∀ V : Set (Matrix (Fin g) (Fin g) ℂ), Convex ℝ V → IsOpen V →
      IsPreconnected {τ | τ ∈ V ∧ Siegel τ ∧ F τ ≠ 0}

def IntegralFractionExtends : Prop :=
  ∀ (g : ℕ) (σ : Type) [Finite σ] (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ),
    (∀ s, SiegelHolomorphic (F s) ∧ ContinuousOn (F s) (siegelDomain g)) →
    ∀ (P Q : MvPolynomial σ ℂ) (a : Polynomial (MvPolynomial σ ℂ)), a.Monic →
      (∃ τ, Siegel τ ∧ aeval (fun s => F s τ) Q ≠ 0) →
      (∀ τ, Siegel τ → aeval (fun s => F s τ) Q ≠ 0 →
        (a.map (aeval (fun s => F s τ)).toRingHom).eval
          (aeval (fun s => F s τ) P / aeval (fun s => F s τ) Q) = 0) →
      ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | Siegel τ} ∧
        ∀ τ, Siegel τ → aeval (fun s => F s τ) Q * v τ = aeval (fun s => F s τ) P

def ThetaMomentRegularOf : Prop := ThetaMomentSummable → ThetaMomentRegular

def ThetaDerivMomentOf : Prop := ThetaMomentRegular → ThetaDerivMoment

def GeneratorsRegularOf : Prop :=
  ThetaMomentRegular → ThetaDerivMoment → SiegelHolomorphicPolynomial → GeneratorsRegular

def IntegralFractionExtendsOf : Prop :=
  SiegelHolomorphicPolynomial → SiegelIdentity → SiegelComplementPreconnected →
    IntegralFractionExtends

end AbcNumberFields.ThetaHeights
