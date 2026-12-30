module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.ModularTransformation
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.BoundedIntegral.Density
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.ThetaCone.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial Filter Topology

def FourierExpansion : Prop :=
  ∀ g M : ℕ, 0 < M → ∃ L : ℕ, 0 < L ∧
    ∃ Φ : MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ →ₗ[ℂ] ((SiegelIndex g → ℤ) → ℂ),
      (∀ G T, Φ G T ≠ 0 → ∀ x : Fin g → ℝ, 0 ≤ ∑ p : SiegelIndex g, (T p : ℝ) * x p.1.1 * x p.1.2) ∧
      (∀ G (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
        HasSum (fun T : SiegelIndex g → ℤ =>
            Φ G T * exp (2 * Real.pi * I * (∑ p : SiegelIndex g, (T p : ℂ) * τ p.1.1 p.1.2) / L))
          (aeval (thetaFrameValue M τ) G)) ∧
      (∀ m T, IsAlgebraic ℚ (Φ (monomial m 1) T)) ∧
      ∀ G, (∀ τ, Siegel τ → aeval (thetaFrameValue M τ) G = 0) → Φ G = 0

def RelationsAlgebraic : Prop :=
  ∀ g M : ℕ, 0 < M → ∀ G : MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ,
    (∀ τ, Siegel τ → aeval (thetaFrameValue M τ) G = 0) →
      G ∈ Submodule.span ℂ {G' | (∀ τ, Siegel τ → aeval (thetaFrameValue M τ) G' = 0) ∧
        ∀ m, IsAlgebraic ℚ (G'.coeff m)}

def SiegelDimensionBound : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k →
    ∀ s : Finset (MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ),
      (∀ G ∈ s, G.IsWeightedHomogeneous (thetaFrameWeight g M) k) →
      LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} =>
        aeval (thetaFrameValue M τ.1) G.1) →
      (s.card : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2)

def ThetaJacobianImage : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∃ h : MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ,
      (∃ τ, Siegel τ ∧ eval (thetaFrameValue M τ) h ≠ 0) ∧
      ∀ x : Characteristic g M ⊕ Frame g M → ℂ,
        (∀ G : MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ,
          (∀ τ, Siegel τ → eval (thetaFrameValue M τ) G = 0) → eval x G = 0) →
        eval x h ≠ 0 → ∃ τ, Siegel τ ∧ ∃ s : ℂ,
          x = Sum.elim (fun c => s * thetaConstant M τ c)
            (fun f => s ^ frameDegree g * frameJacobian M τ f)

namespace SiegelRelations

variable {g M : ℕ} {ε : Type}

def siegelRelations {σ : Type} (F : σ → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial σ ℚ) :=
  RingHom.ker (aeval (R := ℚ) fun s (τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ}) => F s τ.1)

def thetaGenerators (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Characteristic g M ⊕ (Frame g M ⊕ ε) → Matrix (Fin g) (Fin g) ℂ → ℂ :=
  Sum.elim (fun c τ => thetaConstant M τ c) (Sum.elim (fun f τ => frameJacobian M τ f) E)

def thetaWeights (g M : ℕ) (wE : ε → ℕ) : Characteristic g M ⊕ (Frame g M ⊕ ε) → ℕ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => frameDegree g) wE)

abbrev thetaRelations (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) :
    Ideal (MvPolynomial (Characteristic g M ⊕ (Frame g M ⊕ ε)) ℚ) :=
  siegelRelations (thetaGenerators M E)

abbrev ThetaQuotient (M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) : Type :=
  MvPolynomial (Characteristic g M ⊕ (Frame g M ⊕ ε)) ℚ ⧸ thetaRelations M E

def ThetaAnalytic (g M : ℕ) (E : ε → Matrix (Fin g) (Fin g) ℂ → ℂ) (wE : ε → ℕ) : Prop :=
  ∃ _ : (thetaRelations M E).IsPrime,
    (∀ P ∈ thetaRelations M E, ∀ m,
      weightedHomogeneousComponent (thetaWeights g M wE) m P ∈ thetaRelations M E) ∧
    (∀ y, ∃ q : Polynomial (MvPolynomial (Characteristic g M) ℚ), q.Monic ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (Sum.inr y)) ∈ thetaRelations M E) ∧
    (∀ s, ContinuousOn (thetaGenerators M E s) {τ | Siegel τ}) ∧
    (∀ Q ∉ thetaRelations M E, ∀ τ, Siegel τ →
      τ ∈ closure {τ' | Siegel τ' ∧ aeval (fun s => thetaGenerators M E s τ') Q ≠ 0}) ∧
    ∀ P Q : MvPolynomial (Characteristic g M ⊕ (Frame g M ⊕ ε)) ℚ,
      Q ∉ thetaRelations M E →
      IsIntegral (ThetaQuotient M E)
        (algebraMap (ThetaQuotient M E) (FractionRing (ThetaQuotient M E))
            (Ideal.Quotient.mk _ P) /
          algebraMap (ThetaQuotient M E) (FractionRing (ThetaQuotient M E))
            (Ideal.Quotient.mk _ Q)) →
      ∃ v : Matrix (Fin g) (Fin g) ℂ → ℂ, ContinuousOn v {τ | Siegel τ} ∧ ∀ τ, Siegel τ →
        aeval (fun s => thetaGenerators M E s τ) Q * v τ =
          aeval (fun s => thetaGenerators M E s τ) P

def FrameJacobianIntegral : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → ∀ f : Frame g M,
    ∃ q : Polynomial (MvPolynomial (Characteristic g M) ℚ), q.Monic ∧
      (∀ i, (q.coeff i).IsHomogeneous (frameDegree g * (q.natDegree - i))) ∧
      ∀ τ, Siegel τ →
        (q.map (aeval (R := ℚ) (thetaConstant M τ)).toRingHom).eval (frameJacobian M τ f) = 0

def ThetaAnalyticFrames : Prop :=
  ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ThetaAnalytic g M (ε := Empty) Empty.elim Empty.elim

end SiegelRelations

open SiegelRelations

def RelationsAlgebraicOf : Prop := FourierExpansion → RelationsAlgebraic

def SiegelDimensionBoundOf : Prop :=
  FourierExpansion → JacobianModular → SymplecticActionSiegel → SiegelReduction →
    SiegelDominance → ThetaDerivMoment → SiegelDimensionBound

def ThetaConeTrdegBoundOf : Prop := SiegelDimensionBound → ThetaConeTrdegBound

def FrameJacobianIntegralOf : Prop :=
  JacobianBound → ThetaJacobianImage → BoundedIntegral → WeightSplitting → RelationsAlgebraic →
    SiegelIdentity → GeneratorsRegular → SiegelHolomorphicPolynomial → FrameJacobianIntegral

def ThetaAnalyticFramesOf : Prop :=
  FrameJacobianIntegral → WeightSplitting → SiegelIdentity → GeneratorsRegular →
    SiegelHolomorphicPolynomial → IntegralFractionExtends → ThetaAnalyticFrames

end AbcNumberFields.ThetaHeights
