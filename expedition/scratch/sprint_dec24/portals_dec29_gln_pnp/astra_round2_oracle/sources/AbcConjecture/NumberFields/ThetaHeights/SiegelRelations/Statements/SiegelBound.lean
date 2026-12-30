module
public import AbcConjecture.NumberFields.ThetaHeights.SiegelRelations.Statements.Statement

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex MvPolynomial

def IsPosSemidefExponent {g : ℕ} (T : SiegelIndex g → ℤ) : Prop :=
  ∀ x : Fin g → ℝ, 0 ≤ ∑ p : SiegelIndex g, (T p : ℝ) * x p.1.1 * x p.1.2

def siegelExponentTrace {g : ℕ} (T : SiegelIndex g → ℤ) : ℤ :=
  ∑ j : Fin g, T ⟨(j, j), le_refl j⟩

def ThetaConstantModularRoots : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : Characteristic g M ≃ Characteristic g M) (ζ : Characteristic g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
      (∀ T : Finset (Characteristic g M), IsQuarterTransversal M T → IsQuarterTransversal M (T.map σ.toEmbedding)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
        ∃ h : ℂ, h ^ 2 = (symplecticDenominator γ τ).det ∧
          ∀ c, thetaConstant M (symplecticAction γ τ) c = h * ζ c * thetaConstant M τ (σ c)

def JacobianModularRoots : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∃ (σ : Characteristic g M ≃ Characteristic g M) (ζ : Characteristic g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) ∧
      (∀ T : Finset (Characteristic g M), IsQuarterTransversal M T → IsQuarterTransversal M (T.map σ.toEmbedding)) ∧
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
        ∃ h : ℂ, h ^ 2 = (symplecticDenominator γ τ).det ∧
          (∀ c, thetaConstant M (symplecticAction γ τ) c = h * ζ c * thetaConstant M τ (σ c)) ∧
          ∀ f : Frame g M, frameJacobian M (symplecticAction γ τ) f =
            h ^ frameDegree g * (∏ s, ζ (f s)) * frameJacobian M τ (fun s => σ (f s))

def JacobianModularRootsOf : Prop :=
  ThetaConstantModularRoots → ThetaMomentRegular → ThetaDerivMoment → SymplecticActionSiegel →
    ThetaNoCommonZero → JacobianModularRoots

def ImagDetTransform : Prop :=
  ∀ (g : ℕ) (γ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ), γ ∈ symplecticGroup (Fin g) ℤ →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ((symplecticAction γ τ).map Complex.im).det =
        (τ.map Complex.im).det / ‖(symplecticDenominator γ τ).det‖ ^ 2

def PosSemidefExponentCountBound : Prop :=
  ∀ g : ℕ, ∃ C : ℝ, ∀ X : ℝ, 0 ≤ X → ∃ s : Finset (SiegelIndex g → ℤ),
    (∀ T, IsPosSemidefExponent T → (siegelExponentTrace T : ℝ) ≤ X → T ∈ s) ∧
      (s.card : ℝ) ≤ (C * X + 1) ^ (g * (g + 1) / 2)

def NullSiegelVanishing : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ L : ℕ, 0 < L → ∃ ρ : ℝ,
    ∀ (k : ℕ) (G : MvPolynomial (Characteristic g M) ℂ), 1 ≤ k → G.IsHomogeneous k →
    (∀ (σ : Characteristic g M ≃ Characteristic g M) (ζ : Characteristic g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) → ∃ a : (SiegelIndex g → ℤ) → ℂ,
        (∀ T, a T ≠ 0 → IsPosSemidefExponent T ∧ ρ * k ≤ siegelExponentTrace T) ∧
        ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
          HasSum (fun T : SiegelIndex g → ℤ => a T *
              exp (2 * Real.pi * I * (∑ p : SiegelIndex g, (T p : ℂ) * τ p.1.1 p.1.2) /
                (L : ℕ)))
            (eval (fun c => ζ c * thetaConstant M τ (σ c)) G)) →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → eval (thetaConstant M τ) G = 0

def SiegelVanishing : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ L : ℕ, 0 < L → ∃ ρ : ℝ,
    ∀ (k : ℕ) (G : MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ), 1 ≤ k →
    G.IsWeightedHomogeneous (thetaFrameWeight g M) k →
    (∀ (σ : Characteristic g M ≃ Characteristic g M) (ζ : Characteristic g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) → ∃ a : (SiegelIndex g → ℤ) → ℂ,
        (∀ T, a T ≠ 0 → IsPosSemidefExponent T ∧ ρ * k ≤ siegelExponentTrace T) ∧
        ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
          HasSum (fun T : SiegelIndex g → ℤ => a T *
              exp (2 * Real.pi * I * (∑ p : SiegelIndex g, (T p : ℂ) * τ p.1.1 p.1.2) /
                (L : ℕ)))
            (aeval (Sum.elim (fun c => ζ c * thetaConstant M τ (σ c))
              (fun f => (∏ s, ζ (f s)) * frameJacobian M τ (fun s => σ (f s)))) G)) →
      ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → aeval (thetaFrameValue M τ) G = 0

def NullDimensionBound : Prop :=
  ∀ g M : ℕ, ∃ K : ℝ, ∀ k : ℕ, 1 ≤ k → ∀ s : Finset (MvPolynomial (Characteristic g M) ℂ),
    (∀ G ∈ s, G.IsHomogeneous k) →
    LinearIndependent ℂ (fun G : s => fun τ : {τ : Matrix (Fin g) (Fin g) ℂ // Siegel τ} =>
      eval (thetaConstant M τ.1) G.1) →
    (s.card : ℝ) ≤ K * (k : ℝ) ^ (g * (g + 1) / 2)

def ThetaConstantModularRootsOf : Prop :=
  ThetaCharInversion → ThetaCharTranslation → ThetaCharUnimodular → ThetaCharSymmetries →
    SymplecticGenerators → SymplecticActionSiegel → ThetaConstantModularRoots

def SiegelVanishingOf : Prop :=
  JacobianModularRoots → SymplecticActionSiegel → ImagDetTransform → MinkowskiReduction →
    ImagDetMaximum → SiegelReduction → SiegelDominance → ThetaMomentSummable → ThetaDerivMoment →
      SiegelVanishing

def NullSiegelVanishingOfFull : Prop := SiegelVanishing → NullSiegelVanishing

def SiegelDimensionBoundOfVanishing : Prop :=
  FourierExpansion → PosSemidefExponentCountBound → SiegelVanishing → SiegelDimensionBound

def NullDimensionBoundOf : Prop :=
  FourierExpansion → PosSemidefExponentCountBound → NullSiegelVanishing → NullDimensionBound

def ThetaConeTrdegBoundOfNull : Prop := NullDimensionBound → ThetaConeTrdegBound

theorem thetaConeTrdegBound_of_null_stages (hF : FourierExpansion) (hC : PosSemidefExponentCountBound)
    (hV : SiegelVanishing) (hN : NullSiegelVanishingOfFull) (hB : NullDimensionBoundOf)
    (h : ThetaConeTrdegBoundOfNull) : ThetaConeTrdegBound :=
  h (hB hF hC (hN hV))

theorem siegelDimensionBound_of_vanishing_stages (hF : FourierExpansion) (hC : PosSemidefExponentCountBound)
    (hV : SiegelVanishing) (h : SiegelDimensionBoundOfVanishing) : SiegelDimensionBound :=
  h hF hC hV

def twistValue {g M : ℕ} (σ : Characteristic g M ≃ Characteristic g M)
    (ζ : Characteristic g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) :
    Characteristic g M ⊕ Frame g M → ℂ :=
  Sum.elim (fun c => ζ c * thetaConstant M τ (σ c))
    (fun f => (∏ s, ζ (f s)) * frameJacobian M τ (fun s => σ (f s)))

def HasTraceExpansion (g L : ℕ) (t : ℝ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ) : Prop :=
  ∃ a : (SiegelIndex g → ℤ) → ℂ, (∀ T, a T ≠ 0 → IsPosSemidefExponent T ∧ t ≤ siegelExponentTrace T) ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      HasSum (fun T : SiegelIndex g → ℤ => a T *
          exp (2 * Real.pi * I * (∑ p : SiegelIndex g, (T p : ℂ) * τ p.1.1 p.1.2) / L)) (F τ)

def siegelWeighted {g : ℕ} (k : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) : ℝ :=
  ‖F τ‖ * (τ.map Complex.im).det ^ ((k : ℝ) / 4)

def TwistModular : Prop :=
  ∀ g M : ℕ, 2 ∣ M → 0 < M → ∀ γ ∈ symplecticGroup (Fin g) ℤ,
    ∀ (σ : Characteristic g M ≃ Characteristic g M) (ζ : Characteristic g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      ∃ (σ' : Characteristic g M ≃ Characteristic g M) (ζ' : Characteristic g M → ℂ),
        (∀ c, ζ' c ^ (8 * M ^ 2) = 1) ∧ ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
          ∃ h : ℂ, h ^ 2 = (symplecticDenominator γ τ).det ∧
            ∀ (k : ℕ) (G : MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ),
              G.IsWeightedHomogeneous (thetaFrameWeight g M) k →
              aeval (twistValue σ ζ (symplecticAction γ τ)) G =
                h ^ k * aeval (twistValue σ' ζ' τ) G

def TwistContinuous : Prop :=
  ∀ (g M : ℕ) (σ : Characteristic g M ≃ Characteristic g M) (ζ : Characteristic g M → ℂ)
    (G : MvPolynomial (Characteristic g M ⊕ Frame g M) ℂ),
    ContinuousOn (fun τ => aeval (twistValue σ ζ τ) G) {τ | Siegel τ}

def SiegelMaxAttained : Prop :=
  ∀ (g : ℕ) (c a : ℝ) (ι : Type) [Finite ι] [Nonempty ι]
    (F : ι → Matrix (Fin g) (Fin g) ℂ → ℂ), 0 < c → 0 ≤ a →
    (∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∃ γ ∈ symplecticGroup (Fin g) ℤ, IsReducedPoint c (symplecticAction γ τ)) →
    (∀ i, ContinuousOn (F i) {τ | Siegel τ}) →
    (∀ γ ∈ symplecticGroup (Fin g) ℤ, ∀ i, ∃ j, ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ‖F i (symplecticAction γ τ)‖ * ((symplecticAction γ τ).map Complex.im).det ^ a =
        ‖F j τ‖ * (τ.map Complex.im).det ^ a) →
    (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ i (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
      IsReducedPoint c τ → R ≤ ∑ j, (τ j j).im → ‖F i τ‖ * (τ.map Complex.im).det ^ a ≤ ε) →
    ∃ i, ∃ τ₀ : Matrix (Fin g) (Fin g) ℂ, Siegel τ₀ ∧ IsReducedPoint c τ₀ ∧
      ∀ j (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
        ‖F j τ‖ * (τ.map Complex.im).det ^ a ≤ ‖F i τ₀‖ * (τ₀.map Complex.im).det ^ a

def SiegelLineMaximum : Prop :=
  ∀ (g L : ℕ) (c : ℝ), 0 < L → 0 < c → ∃ ρ₀ : ℝ, ∀ (k : ℕ) (F : Matrix (Fin g) (Fin g) ℂ → ℂ)
    (τ₀ : Matrix (Fin g) (Fin g) ℂ), 1 ≤ k → HasTraceExpansion g L (ρ₀ * k) F → Siegel τ₀ →
    IsReducedPoint c τ₀ →
    (∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → siegelWeighted k F τ ≤ siegelWeighted k F τ₀) →
    F τ₀ = 0

def NullSiegelVanishingAt (g M L : ℕ) (ρ : ℝ) : Prop :=
  ∀ (k : ℕ) (G : MvPolynomial (Characteristic g M) ℂ), 1 ≤ k → G.IsHomogeneous k →
    (∀ (σ : Characteristic g M ≃ Characteristic g M) (ζ : Characteristic g M → ℂ),
      (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
      HasTraceExpansion g L (ρ * k) (fun τ => eval (fun c => ζ c * thetaConstant M τ (σ c)) G)) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → eval (thetaConstant M τ) G = 0

def SiegelCuspDecayStep : Prop :=
  ∀ g M L : ℕ, 2 ∣ M → 0 < M → 0 < L → ∀ ρ' : ℝ, NullSiegelVanishingAt g M L ρ' →
    ∃ ρ : ℝ, ∀ c : ℝ, 0 < c → ∀ (k : ℕ) (G : MvPolynomial (Characteristic (g + 1) M ⊕
      Frame (g + 1) M) ℂ), 1 ≤ k → G.IsWeightedHomogeneous (thetaFrameWeight (g + 1) M) k →
      (∀ (σ : Characteristic (g + 1) M ≃ Characteristic (g + 1) M)
        (ζ : Characteristic (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
        HasTraceExpansion (g + 1) L (ρ * k) (fun τ => aeval (twistValue σ ζ τ) G)) →
      ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, ∀ (σ : Characteristic (g + 1) M ≃ Characteristic (g + 1) M)
        (ζ : Characteristic (g + 1) M → ℂ), (∀ c, ζ c ^ (8 * M ^ 2) = 1) →
        ∀ τ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ, Siegel τ → IsReducedPoint c τ →
          R ≤ ∑ j, (τ j j).im → siegelWeighted k (fun τ => aeval (twistValue σ ζ τ) G) τ ≤ ε

def SiegelVanishingOfSplit : Prop :=
  TwistModular → TwistContinuous → SymplecticActionSiegel → ImagDetTransform → SiegelReduction →
    SiegelMaxAttained → SiegelLineMaximum → SiegelCuspDecayStep → SiegelVanishing

def TwistModularOf : Prop := JacobianModularRoots → TwistModular

def TwistContinuousOf : Prop := GeneratorsRegular → SiegelHolomorphicPolynomial → TwistContinuous

def SiegelCuspDecayStepOf : Prop :=
  ThetaMomentSummable → ThetaDerivMoment → SiegelDominance → SiegelCuspDecayStep

theorem siegelVanishing_of_split_stages (hJ : JacobianModularRoots) (hG : GeneratorsRegular)
    (hP : SiegelHolomorphicPolynomial) (hA : SymplecticActionSiegel) (hI : ImagDetTransform)
    (hR : SiegelReduction)
    (hM : SiegelMaxAttained) (hL : SiegelLineMaximum) (hS : ThetaMomentSummable)
    (hD : ThetaDerivMoment) (hDom : SiegelDominance) (hTM : TwistModularOf)
    (hTC : TwistContinuousOf) (hC : SiegelCuspDecayStepOf) (h : SiegelVanishingOfSplit) :
    SiegelVanishing :=
  h (hTM hJ) (hTC hG hP) hA hI hR hM hL (hC hS hD hDom)

end AbcNumberFields.ThetaHeights
