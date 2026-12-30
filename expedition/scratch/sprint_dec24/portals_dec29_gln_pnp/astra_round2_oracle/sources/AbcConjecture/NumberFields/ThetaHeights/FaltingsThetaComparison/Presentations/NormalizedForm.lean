module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.Conjugate

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial MeasureTheory

variable {g M : ℕ}

def biconeValue (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) :
    Characteristic g M ⊕ Characteristic g M → ℂ :=
  Sum.elim (thetaConstant M τ) fun c => thetaFunction M τ z c

def twistedBiconeValue (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : Characteristic g M ≃ Characteristic g M) (ε : Characteristic g M → ℂ) (z : Fin g → ℂ) :
    Characteristic g M ⊕ Characteristic g M → ℂ :=
  Sum.elim (fun c => ε c * thetaConstant M τ (σ c)) fun c => ε c * thetaFunction M τ z (σ c)

def nullDegreeWeight (g M : ℕ) : Characteristic g M ⊕ Characteristic g M → ℕ :=
  Sum.elim (fun _ => 1) fun _ => 0

def functionDegreeWeight (g M : ℕ) : Characteristic g M ⊕ Characteristic g M → ℕ :=
  Sum.elim (fun _ => 0) fun _ => 1

def IsBihomogeneous {R : Type} [CommSemiring R]
    (P : MvPolynomial (Characteristic g M ⊕ Characteristic g M) R) (d e : ℕ) : Prop :=
  P.IsWeightedHomogeneous (nullDegreeWeight g M) d ∧
    P.IsWeightedHomogeneous (functionDegreeWeight g M) e

def IsCanonicalIdentity (M : ℕ) (I : Option (Fin g) → Characteristic g M) (b : Characteristic g M)
    (A B : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ → ∀ z : Fin g → ℂ,
    eval (biconeValue M τ z) B * zJacobian M τ z I =
      (2 * Real.pi * Complex.I) ^ g * eval (biconeValue M τ z) A * thetaConstant M τ b ^ 2 *
        thetaFunction M τ z (I none) ^ (g + 1)

def substituteThetaNulls {L : Type} [Field L] (y : Characteristic g M → L)
    (P : MvPolynomial (Characteristic g M ⊕ Characteristic g M) L) :
    MvPolynomial (Characteristic g M) L :=
  aeval (Sum.elim (fun c => MvPolynomial.C (y c)) X) P

def CanonicalFunctionRational : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (I : Option (Fin g) → Characteristic g M) (b : Characteristic g M),
      thetaConstant M τ b ≠ 0 → (∃ z, zJacobian M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) (d e : ℕ),
        IsBihomogeneous A d e ∧ IsBihomogeneous B d e ∧ IsCanonicalIdentity M I b A B ∧
          ∃ z, eval (biconeValue M τ z) B ≠ 0 ∧ zJacobian M τ z I ≠ 0

def CanonicalIdentityDescent (g M : ℕ) : Prop :=
  0 < M → ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (I : Option (Fin g) → Characteristic g M) (b : Characteristic g M)
      (A B : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) (d e : ℕ),
      IsBihomogeneous A d e → IsBihomogeneous B d e → IsCanonicalIdentity M I b A B →
      ∀ z, eval (biconeValue M τ z) B ≠ 0 → zJacobian M τ z I ≠ 0 →
      ∃ A' B' : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ,
        (∀ m, A'.coeff m ∈ levelCyclotomicField M) ∧ (∀ m, B'.coeff m ∈ levelCyclotomicField M) ∧
        IsBihomogeneous A' d e ∧ IsBihomogeneous B' d e ∧ IsCanonicalIdentity M I b A' B' ∧
          eval (biconeValue M τ z) B' ≠ 0

def CanonicalIdentityExists : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (I : Option (Fin g) → Characteristic g M) (b : Characteristic g M),
      thetaConstant M τ b ≠ 0 → (∃ z, zJacobian M τ z I ≠ 0) →
      ∃ (A B : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ) (d e : ℕ),
        (∀ m, A.coeff m ∈ levelCyclotomicField M) ∧ (∀ m, B.coeff m ∈ levelCyclotomicField M) ∧
        IsBihomogeneous A d e ∧ IsBihomogeneous B d e ∧ IsCanonicalIdentity M I b A B ∧
          ∃ z, eval (biconeValue M τ z) B ≠ 0 ∧ zJacobian M τ z I ≠ 0

def CanonicalIdentityExistsOf : Prop :=
  CanonicalFunctionRational → (∀ g M : ℕ, CanonicalIdentityDescent g M) → CanonicalIdentityExists

def CanonicalIdentityTwist (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (levelRootOfUnity M 1) = levelRootOfUnity M k →
    ∀ σ : Characteristic g M ≃ Characteristic g M, (∀ c, σ c = twistCharacteristic hM k c) →
    ∀ (I : Option (Fin g) → Characteristic g M) (b : Characteristic g M)
      (A B : MvPolynomial (Characteristic g M ⊕ Characteristic g M) ℂ),
      (∀ m, A.coeff m ∈ levelCyclotomicField M) → (∀ m, B.coeff m ∈ levelCyclotomicField M) →
      IsCanonicalIdentity M I b A B →
      ∀ τ' : Matrix (Fin g) (Fin g) ℂ, Siegel τ' → ∀ z : Fin g → ℂ,
        eval (twistedBiconeValue M τ' σ (twistScalar M k) z) (B.map (φ : ℂ →+* ℂ)) *
            ((∏ s, twistScalar M k (I s)) * zJacobian M τ' z (σ ∘ I)) =
          (2 * Real.pi * Complex.I) ^ g *
            eval (twistedBiconeValue M τ' σ (twistScalar M k) z) (A.map (φ : ℂ →+* ℂ)) *
            (twistScalar M k b * thetaConstant M τ' (σ b)) ^ 2 *
            (twistScalar M k (I none) * thetaFunction M τ' z (σ (I none))) ^ (g + 1)

def WronskianRatios : Prop :=
  ∀ (g : ℕ) (f : Option (Fin g) → (Fin g → ℂ) → ℂ) (z : Fin g → ℂ),
    (∀ s, DifferentiableAt ℂ (f s) z) → f none z ≠ 0 →
    (Matrix.of fun j k : Fin g => fderiv ℂ (fun w => f (some j) w / f none w) z (Pi.single k 1)).det *
        f none z ^ (g + 1) =
      (Matrix.of fun s t : Option (Fin g) =>
        t.elim (f s z) fun k => fderiv ℂ (f s) z (Pi.single k 1)).det

def RealizeTwistedAe : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
    (σ : Characteristic g M ≃ Characteristic g M) (ε : Characteristic g M → ℂ),
    Siegel τ' → (∀ c, ε c ≠ 0) → RingHom.ker ρ = twistedThetaRelations L s τ' M σ ε →
    ∀ P Q : MvPolynomial (Characteristic g M) L, ρ Q ≠ 0 →
      (∀ᵐ z, twistedThetaValue s τ' σ ε Q z ≠ 0) ∧
      (∀ᵐ z, thetaRealize s τ' σ ε ρ (ρ P / ρ Q) z =
        twistedThetaValue s τ' σ ε P z / twistedThetaValue s τ' σ ε Q z) ∧
      ∀ᵐ z, fderiv ℂ (thetaRealize s τ' σ ε ρ (ρ P / ρ Q)) z =
        fderiv ℂ (fun w => twistedThetaValue s τ' σ ε P w / twistedThetaValue s τ' σ ε Q w) z

def RealizeTwistedAeOf : Prop := ThetaAnalytic → AnalyticZeroSetNull → RealizeTwistedAe

def ThetaFunctionNotZero : Prop :=
  ∀ (g M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ), 0 < M → Siegel τ →
    ∀ c : Characteristic g M, ∃ z, thetaFunction M τ z c ≠ 0

def TopFormModelOfElements : Prop :=
  ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (g : ℕ) (S : Finset K),
    IntermediateField.adjoin L (S : Set K) = ⊤ → ∀ (x : Fin g → K) (f : K),
      IsTranscendenceBasis L x → f ≠ 0 →
        ∃ m : TopFormModel L K g, (∀ j, (m.coord j : K) = x j) ∧ (m.coeff : K) = f

def RatiosTranscendenceBasis : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (F : Type) [Field F] [Algebra L F]
      (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F), IsThetaCone L i τ M F ρ →
      ρ (X (zeroCharacteristic hM)) ≠ 0 →
      thetaRelations ℂ (RingHom.id ℂ) τ M ≤
        Ideal.map (MvPolynomial.map i) (thetaRelations L i τ M) →
      ∀ I : Option (Fin g) → Characteristic g M, (∃ z, zJacobian M τ z I ≠ 0) →
        ∃ x : Fin g → thetaFunctionField hM ρ,
          (∀ j, (x j : F) = ρ (X (I (some j))) / ρ (X (I none))) ∧ IsTranscendenceBasis L x

def ModelOfIdentity : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (y : Characteristic g M → L) (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F) (b : Characteristic g M)
    (A B : MvPolynomial (Characteristic g M) L) (e : ℕ) (x : Fin g → thetaFunctionField hM ρ),
    A.IsHomogeneous e → B.IsHomogeneous e → ρ A ≠ 0 → ρ B ≠ 0 → y b ≠ 0 →
    ρ (X (zeroCharacteristic hM)) ≠ 0 → IsTranscendenceBasis L x →
    ∃ m : TopFormModel L (thetaFunctionField hM ρ) g,
      (∀ j, (m.coord j : thetaFunctionField hM ρ) = x j) ∧
      ((m.coeff : thetaFunctionField hM ρ) : F) = ρ B / (ρ A * algebraMap L F (y b ^ 2))

def ModelOfIdentityOf : Prop := TopFormModelOfElements → ModelOfIdentity

def DensityOfModel : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] (y : Characteristic g M → L) (F : Type) [Field F]
    [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F)
    (m : TopFormModel L (thetaFunctionField hM ρ) g) (I : Option (Fin g) → Characteristic g M)
    (b : Characteristic g M) (A B : MvPolynomial (Characteristic g M ⊕ Characteristic g M) L)
    (d e : ℕ) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ)
    (σ : Characteristic g M ≃ Characteristic g M) (ε : Characteristic g M → ℂ) (κ : ℂ),
    IsBihomogeneous A d e → IsBihomogeneous B d e → y b ≠ 0 → κ ≠ 0 →
    ρ (substituteThetaNulls y A) ≠ 0 → ρ (X (I none)) ≠ 0 →
    (∀ j, ((m.coord j : thetaFunctionField hM ρ) : F) = ρ (X (I (some j))) / ρ (X (I none))) →
    ((m.coeff : thetaFunctionField hM ρ) : F) =
      ρ (substituteThetaNulls y B) / (ρ (substituteThetaNulls y A) * algebraMap L F (y b ^ 2)) →
    Siegel τ' → (∀ c, ε c ≠ 0) → RingHom.ker ρ = twistedThetaRelations L s τ' M σ ε →
    (fun c => ε c * thetaConstant M τ' (σ c)) = κ • (s ∘ y) →
    (∀ z, eval (twistedBiconeValue M τ' σ ε z) (B.map s) *
          ((∏ t, ε (I t)) * zJacobian M τ' z (σ ∘ I)) =
        (2 * Real.pi * Complex.I) ^ g * eval (twistedBiconeValue M τ' σ ε z) (A.map s) *
          (ε b * thetaConstant M τ' (σ b)) ^ 2 *
          (ε (I none) * thetaFunction M τ' z (σ (I none))) ^ (g + 1)) →
    ∀ᵐ z, formDensity hM m s τ' σ ε z = κ ^ 2 * (2 * Real.pi * Complex.I) ^ g

def DensityOfModelOf : Prop := RealizeTwistedAe → WronskianRatios → ThetaAnalytic → DensityOfModel

def CyclotomicInRange : Prop :=
  ∀ (M : ℕ) (L : Type) [Field L] (i : L →+* ℂ) (ζ : L), i ζ = levelRootOfUnity M 1 →
    ∀ x ∈ levelCyclotomicField M, x ∈ i.range

def NormalizedFormAtOf : Prop :=
  CanonicalIdentityExists → (∀ (g M : ℕ) (hM : 0 < M), CanonicalIdentityTwist g M hM) →
    ModelOfIdentity → DensityOfModel → RatiosTranscendenceBasis → ThetaRelationsOverLLevels →
    ThetaFunctionNotZero → CyclotomicInRange → CyclotomicExponent → ExtendToRingAut →
    ZJacobianNonvanishing → ThetaChiNonvanishing → TwistScalarFacts →
    ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → NormalizedFormAt g M hM

end AbcNumberFields.ThetaHeights
