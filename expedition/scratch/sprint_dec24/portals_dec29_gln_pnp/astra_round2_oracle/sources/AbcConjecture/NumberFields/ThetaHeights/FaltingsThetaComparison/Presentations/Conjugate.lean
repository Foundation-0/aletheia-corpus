module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Statements
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Bicone.Statement
public import AbcConjecture.NumberFields.ThetaHeights.ThetaImage.Statements.Statement
public import AbcConjecture.NumberFields.ThetaHeights.SmoothThetaFamily.ThetaFunctionField

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial

variable {g M : ℕ}

def levelCyclotomicField (M : ℕ) : Subfield ℂ :=
  Subfield.closure {levelRootOfUnity M 1}

def biconeTwist (σ : Characteristic g M ≃ Characteristic g M) (ε : Characteristic g M → ℂ) :
    MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ →ₐ[ℂ]
      MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ :=
  aeval (Sum.elim (fun c => MvPolynomial.C (ε c) * X (Sum.inl (σ c)))
    (fun c => MvPolynomial.C (ε c) * X (Sum.inr (σ c))))

def untwistedConjugate (φ : ℂ ≃+* ℂ) (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    Characteristic g M ⊕ Characteristic g M → ℂ :=
  Sum.elim (fun c => φ (thetaConstant M τ (σ.symm c)) / ε (σ.symm c))
    (fun c => φ (thetaFunction M τ z (σ.symm c)) / ε (σ.symm c))

def BiconeFourierDescent (g M : ℕ) : Prop :=
  0 < M → ∀ P ∈ thetaBiconeIdeal g M,
    P ∈ Submodule.span ℂ {Q : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ |
      Q ∈ thetaBiconeIdeal g M ∧ ∀ m, Q.coeff m ∈ levelCyclotomicField M}

def CyclotomicBiconeTwist (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (levelRootOfUnity M 1) = levelRootOfUnity M k →
    ∀ σ : Characteristic g M ≃ Characteristic g M, (∀ c, σ c = twistCharacteristic hM k c) →
    ∀ P : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ,
      (∀ m, P.coeff m ∈ levelCyclotomicField M) →
      (P ∈ thetaBiconeIdeal g M ↔
        biconeTwist σ (twistScalar M k) (P.map (φ : ℂ →+* ℂ)) ∈ thetaBiconeIdeal g M)

def CyclotomicFieldFacts : Prop :=
  ∀ (g M : ℕ), 0 < M →
    (∀ (ψ : ℂ →+* ℂ) (x : ℂ), x ∈ levelCyclotomicField M → ψ x ∈ levelCyclotomicField M) ∧
      ∀ (k : ℕ) (c : Characteristic g M), twistScalar M k c ∈ levelCyclotomicField M

def ConjugateBiconeZero (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (levelRootOfUnity M 1) = levelRootOfUnity M k →
    ∀ σ : Characteristic g M ≃ Characteristic g M, (∀ c, σ c = twistCharacteristic hM k c) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ z : Fin g → ℂ,
      ∀ P ∈ thetaBiconeIdeal g M, eval (untwistedConjugate φ σ (twistScalar M k) τ z) P = 0

def ConjugateBiconeZeroOf : Prop :=
  CyclotomicFieldFacts → ∀ (g M : ℕ) (hM : 0 < M), BiconeFourierDescent g M →
    CyclotomicBiconeTwist g M hM → ConjugateBiconeZero g M hM

def TwistTransversal : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ), 4 ∣ M → Nat.Coprime k M →
    ∀ σ : Characteristic g M ≃ Characteristic g M, (∀ c, σ c = twistCharacteristic hM k c) →
    ∀ T : Finset (Characteristic g M), IsQuarterTransversal M T → IsQuarterTransversal M (T.map σ.toEmbedding)

def ProportionalThetaNullsSameImage : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ, Siegel τ₁ → Siegel τ₂ → NullProportional M τ₁ τ₂ →
      ∀ z, ∃ z', ThetaProportional M τ₁ τ₂ z z'

def ConjugateFibrePoint (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (levelRootOfUnity M 1) = levelRootOfUnity M k →
    ∀ σ : Characteristic g M ≃ Characteristic g M, (∀ c, σ c = twistCharacteristic hM k c) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), Siegel τ' ∧
        (fun c => twistScalar M k c * thetaConstant M τ' (σ c)) = κ • (φ ∘ thetaConstant M τ) ∧
        ∀ z : Fin g → ℂ, ∃ (r : ℂ) (z' : Fin g → ℂ),
          (fun c => φ (thetaFunction M τ z c)) =
            r • fun c => twistScalar M k c * thetaFunction M τ' z' (σ c)

def ConjugateFibrePointOf : Prop :=
  ThetaBiconeImage → ThetaChiNonvanishing → TwistTransversal → ThetaVectorNonzero →
    ProportionalThetaNullsSameImage → TwistScalarFacts →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
      ConjugateBiconeZero g M hM → ConjugateFibrePoint g M hM

def TwistedRelationsHomogeneous : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ), 1 ≤ g → 0 < M → Siegel τ →
    ∀ P : MvPolynomial (Characteristic g M) ℂ,
      (∀ z, eval (fun c => ε c * thetaFunction M τ z (σ c)) P = 0) →
      ∀ (t : ℂ) (z : Fin g → ℂ), eval (t • fun c => ε c * thetaFunction M τ z (σ c)) P = 0

def ConjugateIdealTrdeg : Prop :=
  ∀ (ι : Type) [Fintype ι] (φ : ℂ ≃+* ℂ) (I : Ideal (MvPolynomial ι ℂ)) (n : ℕ),
    (∃ v : Fin n → MvPolynomial ι ℂ ⧸ I, AlgebraicIndependent ℂ v) →
      ∃ v : Fin n → MvPolynomial ι ℂ ⧸ Ideal.map (MvPolynomial.map (φ : ℂ →+* ℂ)) I,
        AlgebraicIndependent ℂ v

def ConjugateThetaAtZero : Prop :=
  ∀ (M : ℕ) (hM : 0 < M), ConjugateThetaAt 0 M hM

def ConjugateThetaAtOf : Prop :=
  TwistedRelationsHomogeneous → TwistedRelationsPrime → TwistedRelationsTrdeg → PrimeEqOfTrdeg →
    ConjugateIdealTrdeg → ∀ (g M : ℕ) (hM : 0 < M), 1 ≤ g → 2 ≤ M → 2 ∣ M →
      ConjugateFibrePoint g M hM → ConjugateThetaAt g M hM

def ConjugateThetaOut : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ConjugateThetaAt g M hM

end AbcNumberFields.ThetaHeights
