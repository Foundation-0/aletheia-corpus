/- Reading edition
States existence of integral generator data, small norm forms, restriction of scalars with
controlled heights, Witt embeddings multiplying to the norm, and good primes transferring
integer Witt vanishing.
-/

module
public import P.Arithmetic.N.NumberFieldCoordinateReductionData

@[expose] public section

open scoped BigOperators
noncomputable section
namespace ArithmeticCore
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField

def ExistsIntegralGenerator : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ), Module.finrank ℚ F = d →
    ∃ (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)), IntegralGeneratorData F d θ f Δ co

def NormFormSmallCoefficients : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
    IntegralGeneratorData F d θ f Δ co → ∃ Nf : MvPolynomial (Fin d) ℤ, Nf.totalDegree ≤ d ∧
      (∀ a, integerLogHeight (Nf.coeff a) ≤ importedNormFormConstant d * logDiscriminantScale F) ∧
      ∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))

def RestrictScalarsHeightBound : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d k : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
    IntegralGeneratorData F d θ f Δ co → ∀ (ι κ : Type) (ρ : κ → MvPolynomial ι (𝓞 F)) (B : ℝ),
    (∀ i, (ρ i).totalDegree ≤ k) → (∀ i a, Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ B) →
    ∃ ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ, (∀ q, (ρ' q).totalDegree ≤ k) ∧
      (∀ q a, integerLogHeight ((ρ' q).coeff a) ≤ B + importedCRel d k * logDiscriminantScale F) ∧
      ∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (scaleByComplementaryDegree (Δ : 𝓞 F) (k + 1) (ρ i))

def WittEmbeddingsOfNorm : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
    IntegralGeneratorData F d θ f Δ co → ∀ (p : ℕ) [Fact p.Prime], ¬ (p : ℤ) ∣ Δ →
    ∃ σ : Fin d → (𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p)),
      ∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p))

def ExistsGoodPrimeIntegerVanishing : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (n s k J₀ Q : ℕ)
    (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (J : ℝ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (M : ℤ),
    IntegralGeneratorData F d θ f Δ co → Fintype.card ι ≤ k → Fintype.card κ ≤ k → d ≤ k → 0 < n → n ≤ k → s ≤ k →
    Nf.totalDegree ≤ d → (∀ a, integerLogHeight (Nf.coeff a) ≤ importedNormFormConstant d * logDiscriminantScale F) →
    (∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))) →
    (∀ q, (ρ' q).totalDegree ≤ k) →
    (∀ q a, integerLogHeight ((ρ' q).coeff a) ≤ J / (((Q + 1) * importedBlockSize k : ℕ) : ℝ) + importedCRel d k *
        logDiscriminantScale F) →
    (∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (scaleByComplementaryDegree (Δ : 𝓞 F) (k + 1) (ρ i))) →
    PrimeSelectionBound (ι × Fin d) (κ × Fin d) Unit n s (importedBlockSize k) J₀ Q →
    J₀ ≤ J → (((Q + 1) * importedBlockSize k : ℕ) : ℝ) * (1 + Real.log |(discr F : ℝ)|) ≤ J →
    (∀ l, Real.log (max 1 (house (z l : F))) ≤ τ l * J ∧ τ l ≤ 1 / 5) →
    (∀ i, (ρ i).totalDegree ≤ k ∧
      (∀ a, (((Q + 1) * importedBlockSize k : ℕ) : ℝ) * Real.log (max 1 (house (((ρ i).coeff a : 𝓞 F) : F))) ≤ J) ∧
      eval z (ρ i) = 0) →
    (∀ j < s, g j ≤ k ∧ integerLogHeight (Algebra.norm ℤ (z (u j))) ≤ J / 5 ∧ 0 ≤ γ j ∧
      γ j + 1 / k ≤ g j * (integerLogHeight (Algebra.norm ℤ (z (u j))) / J)) →
    M ≠ 0 → integerLogHeight M ≤ k * J →
    ∃ (p : ℕ) (_ : Fact p.Prime), ¬ (p : ℤ) ∣ M * Δ ∧ importedBlockSize k < p ∧
      IntegerWittVanishing p n s (importedBlockSize k) ρ' (fun q => τ q.1 + inverseQuadraticExponent k) (fun j =>
          γ j + inverseQuadraticExponent k * k) (signedNormForm co Nf z u) g
        (fun q => co (z q.1) q.2)

def IntegerVanishingTransfers : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (d : ℕ) (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι] (n s k : ℕ)
    (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)) (Nf : MvPolynomial (Fin d) ℤ)
    (ρ' : κ × Fin d → MvPolynomial (ι × Fin d) ℤ) (z : ι → 𝓞 F) (ρ : κ → MvPolynomial ι (𝓞 F))
    (u : ℕ → ι) (g : ℕ → ℕ) (τ : ι → ℝ) (γ : ℕ → ℝ) (p : ℕ) [Fact p.Prime]
    (σ : Fin d → (𝓞 F →+* WittVector p (PrimeCoordinates.PrimeFieldClosure p))),
    IntegralGeneratorData F d θ f Δ co → d ≤ k → 0 < n →
    (∀ m : Fin d → ℤ, eval m Nf = Algebra.norm ℤ (∑ a : Fin d, m a • θ ^ (a : ℕ))) →
    (∀ i, (ρ i).totalDegree ≤ k) →
    (∀ i, ∑ b : Fin d, C (θ ^ (b : ℕ)) * map (Int.castRingHom (𝓞 F)) (ρ' (i, b)) =
        aeval (fun l : ι => ∑ a : Fin d, C (θ ^ (a : ℕ)) * X (l, a)) (scaleByComplementaryDegree (Δ : 𝓞 F) (k + 1) (ρ i))) →
    ¬ (p : ℤ) ∣ Δ → (∀ x, ∏ i, σ i x = ((Algebra.norm ℤ x : ℤ) : WittVector p (PrimeCoordinates.PrimeFieldClosure p))) →
    IntegerWittVanishing p n s (importedBlockSize k) ρ' (fun q => τ q.1 + inverseQuadraticExponent k) (fun j =>
        γ j + inverseQuadraticExponent k * k) (signedNormForm co Nf z u) g
        (fun q => co (z q.1) q.2) →
    NumberFieldWittVanishing p n s k σ z ρ u g τ γ

end ArithmeticCore
