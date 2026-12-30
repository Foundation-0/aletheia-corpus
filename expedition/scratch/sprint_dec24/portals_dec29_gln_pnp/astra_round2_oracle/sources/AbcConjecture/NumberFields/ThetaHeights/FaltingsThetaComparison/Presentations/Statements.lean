module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.ThetaStatements

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial NumberField

variable {g M : ℕ}

def levelRootOfUnity (M k : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * k / ((M ^ 2 : ℕ) : ℂ))

def twistCharacteristic (hM : 0 < M) (k : ℕ) (c : Characteristic g M) : Characteristic g M :=
  (c.1, fun j => ⟨k * (c.2 j : ℕ) % M, Nat.mod_lt _ hM⟩)

def twistScalar (M k : ℕ) (c : Characteristic g M) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I *
    ∑ j, ((c.1 j : ℕ) : ℂ) * ((k * (c.2 j : ℕ) / M : ℕ) : ℂ) / M)

def ConjugatePresentationsAt (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ →
        ∀ (s : L →+* ℂ) (k : ℕ), Nat.Coprime k M →
          (∀ ζ : L, i ζ = levelRootOfUnity M 1 → s ζ = levelRootOfUnity M k) →
          ∀ σ : Characteristic g M ≃ Characteristic g M, (∀ c, σ c = twistCharacteristic hM k c) →
          ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), Siegel τ' ∧
            RingHom.ker ρ = twistedThetaRelations L s τ' M σ (twistScalar M k) ∧
            (fun c => twistScalar M k c * thetaConstant M τ' (σ c)) = κ • (s ∘ y)

def NormalizedFormAt (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ →
        ∃ m₀ : TopFormModel L (thetaFunctionField hM ρ) g,
          ∀ (s : L →+* ℂ) (k : ℕ), Nat.Coprime k M →
            (∀ ζ : L, i ζ = levelRootOfUnity M 1 → s ζ = levelRootOfUnity M k) →
            ∀ σ : Characteristic g M ≃ Characteristic g M, (∀ c, σ c = twistCharacteristic hM k c) →
            ∀ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), Siegel τ' →
              RingHom.ker ρ = twistedThetaRelations L s τ' M σ (twistScalar M k) →
              (fun c => twistScalar M k c * thetaConstant M τ' (σ c)) = κ • (s ∘ y) →
              ∀ᵐ z, formDensity hM m₀ s τ' σ (twistScalar M k) z =
                κ ^ 2 * (2 * Real.pi * Complex.I) ^ g

def BracketIntegralAt (g M : ℕ) (hM : 0 < M) (N₁ : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L) (κ : ℂ),
      thetaConstant M τ = κ • (i ∘ y) → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ → ∀ m₀ : TopFormModel L (thetaFunctionField hM ρ) g,
          (∀ᵐ z, formDensity hM m₀ i τ (Equiv.refl _) (fun _ => 1) z =
            κ ^ 2 * (2 * Real.pi * Complex.I) ^ g) →
          ThetaFormIntegral hM ρ y m₀ N₁

def ThetaPresentationPartsOut : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ N₁ : ℕ, 0 < N₁ ∧
    ConjugatePresentationsAt g M hM ∧ NormalizedFormAt g M hM ∧ BracketIntegralAt g M hM N₁

def ThetaPresentationsOut : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M → ∃ N₁ : ℕ, 0 < N₁ ∧
    ThetaPresentationsAt g M hM N₁

def CyclotomicExponent : Prop :=
  ∀ (M : ℕ), 0 < M → ∀ (L : Type) [Field L] (i s : L →+* ℂ),
    (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
    (∃ ζ : L, i ζ = levelRootOfUnity M 1) ∧
      ∃ k : ℕ, Nat.Coprime k M ∧ ∀ ζ : L, i ζ = levelRootOfUnity M 1 → s ζ = levelRootOfUnity M k

def TwistBijective : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ), Nat.Coprime k M →
    ∃ σ : Characteristic g M ≃ Characteristic g M, ∀ c, σ c = twistCharacteristic hM k c

def TwistScalarFacts : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (k : ℕ),
    (∀ c : Characteristic g M, ‖twistScalar M k c‖ = 1) ∧
      (∀ c : Characteristic g M, twistCharacteristic hM 1 c = c) ∧
      (∀ c : Characteristic g M, twistScalar M 1 c = 1)

def TwistedRelationsRefl : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (i : L →+* ℂ) (τ : Matrix (Fin g) (Fin g) ℂ),
    twistedThetaRelations L i τ M (Equiv.refl _) (fun _ => 1) = thetaRelations L i τ M

def ThetaPresentationsAtOf : Prop :=
  CyclotomicExponent → TwistBijective → TwistScalarFacts → TwistedRelationsRefl →
    ∀ (g M : ℕ) (hM : 0 < M) (N₁ : ℕ), ConjugatePresentationsAt g M hM → NormalizedFormAt g M hM →
      BracketIntegralAt g M hM N₁ → ThetaPresentationsAt g M hM N₁

def ExtendToRingAut : Prop :=
  ∀ (L : Type) [Field L] [NumberField L] (i s : L →+* ℂ), ∃ φ : ℂ ≃+* ℂ, ∀ a, φ (i a) = s a

def ConjugateThetaAt (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ (φ : ℂ ≃+* ℂ) (k : ℕ), Nat.Coprime k M → φ (levelRootOfUnity M 1) = levelRootOfUnity M k →
    ∀ σ : Characteristic g M ≃ Characteristic g M, (∀ c, σ c = twistCharacteristic hM k c) →
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
      ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (κ : ℂ), Siegel τ' ∧
        (fun c => twistScalar M k c * thetaConstant M τ' (σ c)) = κ • (φ ∘ thetaConstant M τ) ∧
        ∀ P : MvPolynomial (Characteristic g M) ℂ,
          (∀ z, eval (fun c => thetaFunction M τ z c) P = 0) ↔
            ∀ z, eval (fun c => twistScalar M k c * thetaFunction M τ' z (σ c))
              (P.map (φ : ℂ →+* ℂ)) = 0

def ConjugatePresentationsAtOf : Prop :=
  CyclotomicExponent → ExtendToRingAut →
    ∀ (g M : ℕ) (hM : 0 < M), ConjugateThetaAt g M hM → ConjugatePresentationsAt g M hM

end AbcNumberFields.ThetaHeights
