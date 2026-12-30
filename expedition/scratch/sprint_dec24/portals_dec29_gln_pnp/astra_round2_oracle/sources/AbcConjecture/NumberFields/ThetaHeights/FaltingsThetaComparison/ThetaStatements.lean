module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Statements
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Valuation
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsScheme.Defs

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open MvPolynomial IsDedekindDomain NumberField MeasureTheory

variable {g M : ℕ}

def periodDomain (τ : Matrix (Fin g) (Fin g) ℂ) (r : ℝ) : Set (Fin g → ℂ) :=
  {z | ∃ p q : Fin g → ℝ, (∀ j, p j ∈ Set.Ico 0 r ∧ q j ∈ Set.Ico 0 r) ∧
    z = (fun j => (p j : ℂ)) + Matrix.mulVec τ fun j => (q j : ℂ)}

def periodLatticePoint (τ : Matrix (Fin g) (Fin g) ℂ) (M : ℕ) (p q : Fin g → ℤ) : Fin g → ℂ :=
  (fun j => (M : ℂ) * p j) + Matrix.mulVec τ fun j => (M : ℂ) * q j

def RatiosSeparate {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ) : Prop :=
  ∃ Z : Set (Fin g → ℂ), volume Z = 0 ∧ ∀ z ∈ periodDomain τ' M \ Z, ∀ z' ∈ periodDomain τ' M \ Z,
    z ≠ z' → ∃ c, thetaRealize s τ' σ ε ρ (ρ (X c) / ρ (X (zeroCharacteristic hM))) z ≠
      thetaRealize s τ' σ ε ρ (ρ (X c) / ρ (X (zeroCharacteristic hM))) z'

def ThetaFormIntegral {L : Type} [Field L] [NumberField L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F) (y : Characteristic g M → L)
    (m₀ : TopFormModel L (thetaFunctionField hM ρ) g) (N₁ : ℕ) : Prop :=
  ∀ (L' : Type) [Field L'] [NumberField L'] [Algebra L L'] (K' : Type) [Field K'] [Algebra L' K']
    [Algebra (thetaFunctionField hM ρ) K'] [Algebra L K'] [IsScalarTower L L' K']
    [IsScalarTower L (thetaFunctionField hM ρ) K'] (b : Characteristic g M)
    (a : Fin (g + 1) → Characteristic g M → L') (β : K'),
    y b ≠ 0 → thetaLinearForm hM ρ (a 0) ≠ (0 : K') → m₀.formIn L' K' ≠ 0 →
    exteriorPower.ιMulti K' g (fun j => KaehlerDifferential.D L' K'
        (thetaLinearForm hM ρ (a j.succ) / thetaLinearForm hM ρ (a 0))) =
      β • (algebraMap L K' (y b ^ 2) • m₀.formIn L' K') →
    IsIntegral (Algebra.adjoin ℤ
      (Set.range (fun e : integralClosure ℤ L' => algebraMap L' K' e) ∪
        Set.range (fun jc : Fin (g + 1) × Characteristic g M => algebraMap L' K' (a jc.1 jc.2)) ∪
        Set.range (fun c => algebraMap L K' (y c / y b)) ∪
        Set.range (fun c => algebraMap (thetaFunctionField hM ρ) K' (thetaRatio hM ρ c) /
          thetaLinearForm hM ρ (a 0))))
      ((N₁ : K') * β)

def ThetaProjectionDegree {L : Type} [Field L] (hM : 0 < M) {F : Type} [Field F] [Algebra L F]
    (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F) (δ : ℕ) : Prop :=
  ∀ (L'' : Type) [Field L''] [Algebra L L''] (K'' : Type) [Field K''] [Algebra L'' K'']
    [Algebra (thetaFunctionField hM ρ) K''] [Algebra L K''] [IsScalarTower L L'' K'']
    [IsScalarTower L (thetaFunctionField hM ρ) K''] (a : Fin (g + 1) → Characteristic g M → L''),
    IntermediateField.adjoin L'' (Set.range (algebraMap (thetaFunctionField hM ρ) K'')) = ⊤ →
    AlgebraicIndependent L'' (fun j : Fin g =>
      thetaLinearForm hM ρ (a j.succ) / thetaLinearForm hM ρ (a 0) : Fin g → K'') →
    FiniteDimensional (IntermediateField.adjoin L'' (Set.range fun j : Fin g =>
        (thetaLinearForm hM ρ (a j.succ) / thetaLinearForm hM ρ (a 0) : K''))) K'' ∧
      Module.finrank (IntermediateField.adjoin L'' (Set.range fun j : Fin g =>
        (thetaLinearForm hM ρ (a j.succ) / thetaLinearForm hM ρ (a 0) : K''))) K'' ≤ δ

def ThetaNormalizedFormAt {L : Type} [Field L] [NumberField L] (hM : 0 < M) {F : Type} [Field F]
    [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F) (y : Characteristic g M → L)
    (N₁ : ℕ) : Prop :=
  ∃ m₀ : TopFormModel L (thetaFunctionField hM ρ) g, ThetaFormIntegral hM ρ y m₀ N₁ ∧
    ∀ s : L →+* ℂ, ∃ (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Characteristic g M ≃ Characteristic g M)
      (ε : Characteristic g M → ℂ) (κ : ℂ), Siegel τ' ∧ (∀ c, ‖ε c‖ = 1) ∧
      RingHom.ker ρ = twistedThetaRelations L s τ' M σ ε ∧
      (fun c => ε c * thetaConstant M τ' (σ c)) = κ • (s ∘ y) ∧
      ∀ᵐ z, formDensity hM m₀ s τ' σ ε z = κ ^ 2 * (2 * Real.pi * Complex.I) ^ g

def ThetaPresentationsAt (g M : ℕ) (hM : 0 < M) (N₁ : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        ThetaRelationsDefinedOver L i τ M →
        ∃ (L₁ : Type) (_ : Field L₁) (_ : NumberField L₁) (_ : Algebra L L₁) (i₁ : L₁ →+* ℂ),
          i₁.comp (algebraMap L L₁) = i ∧ Module.finrank L L₁ ≤ 4 ∧
          ∀ (F₁ : Type) [Field F₁] [Algebra L₁ F₁]
            (ρ₁ : MvPolynomial (Characteristic g M) L₁ →ₐ[L₁] F₁), IsThetaCone L₁ i₁ τ M F₁ ρ₁ →
            ThetaNormalizedFormAt hM ρ₁ (algebraMap L L₁ ∘ y) N₁

def ThetaConstantLowerBoundAt (g M : ℕ) (b₀ : ℝ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    b₀ ≤ (⨆ c, ‖thetaConstant M τ c‖) ^ 4 * (τ.map Complex.im).det

def ThetaFieldConstantsAt (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        ThetaRelationsDefinedOver L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ → ∀ (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ), Siegel τ' → (∀ c, ‖ε c‖ = 1) →
          RingHom.ker ρ = twistedThetaRelations L s τ' M σ ε →
          ∀ k : thetaFunctionField hM ρ, (∃ c : ℂ, ∀ᵐ z, thetaRealize s τ' σ ε ρ (k : F) z = c) →
            k ∈ Set.range (algebraMap L (thetaFunctionField hM ρ))

def ThetaProjectionDegreeAt (g M : ℕ) (hM : 0 < M) (δ : ℕ) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ → ThetaProjectionDegree hM ρ δ

def ThetaRatiosSeparateAt (g M : ℕ) (hM : 0 < M) : Prop :=
  ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ → ∀ (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ), Siegel τ' → (∀ c, ‖ε c‖ = 1) →
          RingHom.ker ρ = twistedThetaRelations L s τ' M σ ε → RatiosSeparate hM ρ s τ' σ ε

def ThetaInputsOut : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∃ (N₁ δ : ℕ) (b₀ : ℝ), 0 < N₁ ∧ 0 < b₀ ∧ ThetaPresentationsAt g M hM N₁ ∧
      ThetaConstantLowerBoundAt g M b₀ ∧ ThetaFieldConstantsAt g M hM ∧
      ThetaProjectionDegreeAt g M hM δ ∧ ThetaRatiosSeparateAt g M hM

def RealizeConstant : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ),
    Siegel τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = twistedThetaRelations L s τ' M σ ε →
    ∀ a : L, ∀ᵐ z, thetaRealize s τ' σ ε ρ (algebraMap L F a) z = s a

def DensityOfMultiple : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ)
    (m m' : TopFormModel L (thetaFunctionField hM ρ) g) (e : thetaFunctionField hM ρ),
    Siegel τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = twistedThetaRelations L s τ' M σ ε →
    TopFormModel.form m = e • TopFormModel.form m' →
    ∀ᵐ z, formDensity hM m s τ' σ ε z =
      thetaRealize s τ' σ ε ρ (e : F) z * formDensity hM m' s τ' σ ε z

def ArchSqNormGeDensity : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ)
    (m : TopFormModel L (thetaFunctionField hM ρ) g) (c : ℂ),
    Siegel τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = twistedThetaRelations L s τ' M σ ε →
    RatiosSeparate hM ρ s τ' σ ε → (∀ᵐ z, formDensity hM m s τ' σ ε z = c) →
    ENNReal.ofReal (τ'.map Complex.im).det * (‖c‖₊ : ENNReal) ^ 2 ≤ m.archSqNorm s

def RegularDensityConstant : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ)
    (m : TopFormModel L (thetaFunctionField hM ρ) g),
    Siegel τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = twistedThetaRelations L s τ' M σ ε →
    RatiosSeparate hM ρ s τ' σ ε → m.Regular → ∃ c : ℂ, ∀ᵐ z, formDensity hM m s τ' σ ε z = c

def SquareIntegrableQuotientEntire : Prop :=
  ∀ (g : ℕ) (P Q : (Fin g → ℂ) → ℂ), Differentiable ℂ P → Differentiable ℂ Q → (∀ᵐ z, Q z ≠ 0) →
    (∀ K : Set (Fin g → ℂ), IsCompact K → ∫⁻ z in K, (‖P z / Q z‖₊ : ENNReal) ^ 2 < ⊤) →
    ∃ H : (Fin g → ℂ) → ℂ, Differentiable ℂ H ∧ ∀ z, P z = H z * Q z

def DensityPeriodicQuotient : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ)
    (m : TopFormModel L (thetaFunctionField hM ρ) g),
    Siegel τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = twistedThetaRelations L s τ' M σ ε →
    RatiosSeparate hM ρ s τ' σ ε → m.Regular →
    ∃ P Q : (Fin g → ℂ) → ℂ, Differentiable ℂ P ∧ Differentiable ℂ Q ∧ (∀ᵐ z, Q z ≠ 0) ∧
      (∀ᵐ z, formDensity hM m s τ' σ ε z = P z / Q z) ∧
      (∀ p q, ∀ᵐ z, P (z + periodLatticePoint τ' M p q) * Q z =
        P z * Q (z + periodLatticePoint τ' M p q)) ∧
      ∀ K : Set (Fin g → ℂ), IsCompact K → ∫⁻ z in K, (‖P z / Q z‖₊ : ENNReal) ^ 2 < ⊤

def RegularDensityConstantOf : Prop :=
  SquareIntegrableQuotientEntire → DensityPeriodicQuotient → RegularDensityConstant

def RegularFormMultiple : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (F : Type) [Field F] [Algebra L F]
    (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F) (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ)
    (m m₀ : TopFormModel L (thetaFunctionField hM ρ) g) (c₀ : ℂ),
    Siegel τ' → (∀ c, ‖ε c‖ = 1) → RingHom.ker ρ = twistedThetaRelations L s τ' M σ ε →
    RatiosSeparate hM ρ s τ' σ ε →
    (∀ k : thetaFunctionField hM ρ, (∃ c : ℂ, ∀ᵐ z, thetaRealize s τ' σ ε ρ (k : F) z = c) →
      k ∈ Set.range (algebraMap L (thetaFunctionField hM ρ))) →
    c₀ ≠ 0 → (∀ᵐ z, formDensity hM m₀ s τ' σ ε z = c₀) → m.Regular →
    ∃ a : L, a ≠ 0 ∧ TopFormModel.form m = algebraMap L (thetaFunctionField hM ρ) a • TopFormModel.form m₀

def RegularFormMultipleOf : Prop :=
  DensityOfMultiple → RegularDensityConstant → RegularFormMultiple

def ArchBoundOfDensity : Prop :=
  ∀ (g M : ℕ) (L : Type) [Field L] (s : L →+* ℂ) (τ' : Matrix (Fin g) (Fin g) ℂ) (σ : Characteristic g M ≃ Characteristic g M)
    (ε : Characteristic g M → ℂ) (y : Characteristic g M → L) (a : L) (κ : ℂ) (b₀ : ℝ)
    (A : ENNReal), a ≠ 0 → 0 < b₀ → (∀ c, ‖ε c‖ = 1) →
    (fun c => ε c * thetaConstant M τ' (σ c)) = κ • (s ∘ y) →
    b₀ ≤ (⨆ c, ‖thetaConstant M τ' c‖) ^ 4 * (τ'.map Complex.im).det → A ≠ ⊤ →
    ENNReal.ofReal (τ'.map Complex.im).det *
        (‖s a * κ ^ 2 * (2 * Real.pi * Complex.I) ^ g‖₊ : ENNReal) ^ 2 ≤ A →
    Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log ((2 * Real.pi) ^ g * Real.sqrt b₀) ≤
      (1 / 2 : ℝ) * Real.log A.toReal

def FormInOfForm : Prop :=
  ∀ (g : ℕ) (L K : Type) [Field L] [NumberField L] [Field K] [Algebra L K] (m m₀ : TopFormModel L K g)
    (a : L) (L' K' : Type) [Field L'] [Field K'] [Algebra L L'] [Algebra L' K'] [Algebra K K']
    [Algebra L K'] [IsScalarTower L L' K'] [IsScalarTower L K K'],
    TopFormModel.form m = algebraMap L K a • TopFormModel.form m₀ →
    m.formIn L' K' = algebraMap L K' a • m₀.formIn L' K'

def FinitePlaceBound : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (L : Type) [Field L] [NumberField L] (y : Characteristic g M → L)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F)
    (m m₀ : TopFormModel L (thetaFunctionField hM ρ) g) (a : L) (N₁ δ : ℕ),
    ρ (X (zeroCharacteristic hM)) ≠ 0 → y ≠ 0 → a ≠ 0 → 0 < N₁ → ThetaFormIntegral hM ρ y m₀ N₁ →
    ThetaProjectionDegree hM ρ δ →
    TopFormModel.form m = algebraMap L (thetaFunctionField hM ρ) a • TopFormModel.form m₀ →
    ∀ (w : HeightOneSpectrum (𝓞 L)) (L' : Type) [Field L'] [NumberField L'] [Algebra L L']
      (K' : Type) [Field K'] [Algebra L K'] [Algebra L' K'] [Algebra (thetaFunctionField hM ρ) K']
      [IsScalarTower L L' K'] [IsScalarTower L (thetaFunctionField hM ρ) K']
      (w' : HeightOneSpectrum (𝓞 L')),
      Function.Injective (Algebra.TensorProduct.productMap
        (IsScalarTower.toAlgHom L (thetaFunctionField hM ρ) K') (IsScalarTower.toAlgHom L L' K')) →
      IntermediateField.adjoin L' (Set.range (algebraMap (thetaFunctionField hM ρ) K')) = ⊤ →
      IsAbovePlace w w' →
      ∃ O : ValuationSubring K', (∀ c : L', algebraMap L' K' c ∈ O ↔ w'.valuation L' c ≤ 1) ∧
        (∀ x : K', ∃ k : ℕ, algebraMap L K' ((Ideal.absNorm w.asIdeal : L) ^ k) * x ∈ O) ∧
        (m.logNormSet w w' O).Nonempty ∧ ∀ t ∈ m.logNormSet w w' O,
          Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
            Real.log (FinitePlace.mk w ((N₁ * δ.factorial ^ (4 * g) : ℕ) : L)) ≤ t

def FiniteLocalBoundOut : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, ∀ hM : 0 < M, M₀ ∣ M →
    ∃ (N : ℕ) (b : ℝ) (N₁ : ℕ), 0 < N ∧ 0 < b ∧
    ∀ τ : Matrix (Fin g) (Fin g) ℂ, Siegel τ →
    ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (y : Characteristic g M → L),
      ProportionalTo i (thetaConstant M τ) y → (∃ ζ : L, IsPrimitiveRoot ζ (M ^ 2)) →
        ThetaRelationsDefinedOver L i τ M →
      ∀ (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
        IsThetaCone L i τ M F ρ → ThetaNormalizedFormAt hM ρ y N₁ →
        ∀ m : TopFormModel L (thetaFunctionField hM ρ) g, m.Regular →
          ∃ a : L, a ≠ 0 ∧
            (∀ w : HeightOneSpectrum (𝓞 L),
              ((Real.log (FinitePlace.mk w a) - 2 * Real.log (⨆ c, FinitePlace.mk w (y c)) +
                Real.log (FinitePlace.mk w (N : L)) : ℝ) : EReal) ≤ m.finLogNorm w) ∧
            ∀ s : L →+* ℂ,
              ((Real.log ‖s a‖ - 2 * Real.log (⨆ c, ‖s (y c)‖) + Real.log b : ℝ) : EReal) ≤
                ((1 / 2 : ℝ) : EReal) * ENNReal.log (m.archSqNorm s)

def FinitePlaceBoundOf : Prop :=
  GaussExtension → LinearNoetherNormalization → LogFormBound → LogNormSetRestrict → FormInOfForm →
    FinitePlaceBound

def ThetaConeBaseChange : Prop :=
  ∀ (g M : ℕ) (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (L : Type) [Field L] [NumberField L]
    (i : L →+* ℂ) (L₁ : Type) [Field L₁] [NumberField L₁] [Algebra L L₁] (i₁ : L₁ →+* ℂ)
    (F : Type) [Field F] [Algebra L F] (ρ : MvPolynomial (Characteristic g M) L →ₐ[L] F),
    Siegel τ → i₁.comp (algebraMap L L₁) = i → IsThetaCone L i τ M F ρ →
    ThetaRelationsDefinedOver L i τ M →
    (∀ k : thetaFunctionField hM ρ, IsAlgebraic L k →
      k ∈ Set.range (algebraMap L (thetaFunctionField hM ρ))) →
    ∃ (F₁ : Type) (_ : Field F₁) (_ : Algebra L₁ F₁)
      (ρ₁ : MvPolynomial (Characteristic g M) L₁ →ₐ[L₁] F₁)
      (φ : thetaFunctionField hM ρ →+* thetaFunctionField hM ρ₁),
      IsThetaCone L₁ i₁ τ M F₁ ρ₁ ∧ ThetaRelationsDefinedOver L₁ i₁ τ M ∧
        IsCompositum (algebraMap L L₁) (algebraMap L (thetaFunctionField hM ρ))
          (algebraMap L₁ (thetaFunctionField hM ρ₁)) φ

def LogHeightBaseChange : Prop :=
  ∀ (L L₁ : Type) [Field L] [NumberField L] [Field L₁] [NumberField L₁] [Algebra L L₁] (ι : Type)
    [Fintype ι] (y : ι → L),
    Height.logHeight (algebraMap L L₁ ∘ y) = Module.finrank L L₁ * Height.logHeight y

end AbcNumberFields.ThetaHeights
