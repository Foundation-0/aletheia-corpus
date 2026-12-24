/- Reading edition
Defines levelwise algebraicity, irreducibility and conjugacy conditions, together with
integral lifting and Lie subalgebra transport hypotheses for Galois actions on Lie
domains.
-/

import P.Siegel.T.ThetaFormsAndAnalyticAlgebraicityCriteria
import P.Siegel.A.AbstractAtypicalIntersectionFramework

set_option autoImplicit false
noncomputable section
namespace Siegel2
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

def LieDomainAlgebraicityAtLevel (g M : ℕ) : Prop := ∀ (𝔩 : Lie g) τ, TorsionMatrixCompatibility 𝔩 τ →
  Subvariety2 (thetaForms M) (orbitSet (diagonal_equalizer_stable g M) (lieLocus 𝔩 τ)) ∧ dim (thetaForms M) (orbitSet (diagonal_equalizer_stable g M) (lieLocus 𝔩 τ)) = hFinMod 𝔩 τ
def IsAnalyticallyIrreducible (B : Set (CoordinateFamily g)) : Prop := ∀ M', ∀ f ∈ thetaForms M', ∀ f' ∈ thetaForms M', (∀ τ ∈ B, f τ * f' τ = 0) →
  (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0
def IsIrreducibleAtLevelMultiples (M : ℕ) (B : Set (CoordinateFamily g)) : Prop := ∀ M', 0 < M' → M ∣ M' → ∀ f ∈ thetaForms M', ∀ f' ∈ thetaForms M',
  (∀ τ ∈ B, f τ * f' τ = 0) → (∀ τ ∈ B, f τ = 0) ∨ ∀ τ ∈ B, f' τ = 0
def IsMonotoneSubadditive (M : ℕ) (B : Set (CoordinateFamily g)) (𝔩 : Lie g) : Prop :=
  ∀ A ∈ 𝔩, ∃ (n : ℕ) (c : Fin n → ℚ) (γ : Fin n → SubFamily g),
    (∀ i, γ i ∈ diagonal_equalizer_stable g M ∧ ∀ τ ∈ B, act2 (γ i).1 τ ∈ B) ∧ ∀ Y : MatrixFamily g ℚ, IsInfinitesimallySymplectic Y →
      A * Y - Y * A = ∑ i, c i • (intToRat (γ i).1 * Y * intToRat (γ i)⁻¹.1 - Y)
def IrreducibleLieLiftAtLevel (g M : ℕ) : Prop := ∀ W : Set (CoordinateFamily g), Subvariety2 (thetaForms M) W →
  ∃ (B : Set (CoordinateFamily g)) (h : CoordinateFamily g → ℂ) (𝔩 : Lie g), B ⊆ W ∧ h ∈ thetaForms M ∧ (∃ τ ∈ W, h τ ≠ 0) ∧
    (∀ τ ∈ W, h τ ≠ 0 → τ ∈ orbitSet (diagonal_equalizer_stable g M) B) ∧ IsAnalyticallyIrreducible B ∧ (∀ τ ∈ B, IsMinimalLie 𝔩 τ ∧ B ⊆ lieLocus 𝔩 τ) ∧ IsMonotoneSubadditive M B 𝔩
theorem lie_domain_algebraicity_by_level : ThetaAlgebraicityFromTorsion = ∀ g, EventuallyOnPositiveMultiples (LieDomainAlgebraicityAtLevel g) := rfl
theorem irreducible_lie_lift_by_level : PrimeFiltrationFamily = ∀ g, EventuallyOnPositiveMultiples (IrreducibleLieLiftAtLevel g) := rfl
def AdmissibleLevel (g M : ℕ) : Prop := 0 < M ∧ ∀ M', 0 < M' → M ∣ M' → ∃ 𝒯, GradingRep g M' 𝒯
def IsConjugateAtLevel (σ : ℂ ≃+* ℂ) (u : ℕ → MatrixFamily g ℤ) (N : ℕ) (τ τ' : CoordinateFamily g) : Prop :=
  ∃ u₁, GaloisCompatibleData σ τ τ' u₁ ∧ CongruentMod N (u₁ N) (u N)
def MapsIntoAtAllLevels (σ : ℂ ≃+* ℂ) (u : ℕ → MatrixFamily g ℤ) (B X : Set (CoordinateFamily g)) : Prop :=
  ∀ N, 0 < N → ∀ τ ∈ B, ∃ τ' ∈ X, IsConjugateAtLevel σ u N τ τ'
def GeneralPosition2 (X : Set (CoordinateFamily g)) (x : CoordinateFamily g) : Prop := x ∈ X ∧ ∀ γ : SubFamily g, act2 γ.1 x ∈ X → act2 γ.1 '' X = X

def ConjugateExistenceAtEveryLevel : Prop := ∀ g σ (τ τ' : CoordinateFamily g) u, GaloisCompatibleData σ τ τ' u → ∀ N, 0 < N → ∀ τ₁ ∈ siegelProof g, ∃ τ₁', IsConjugateAtLevel σ u N τ₁ τ₁'
def ThetaTranslationAndLevelMonotonicity : Prop := ∀ g, (∀ (τ : CoordinateFamily g) (y : SymplecticIndex g → ℚ) (m : SymplecticIndex g → ℤ), exceptionRateNNReal τ (fun i => y i + m i) =
    ex ((∑ j, ((y (.inl j) : ℂ) * m (.inr j) - y (.inr j) * m (.inl j) + m (.inl j) * m (.inr j))) / 2) * exceptionRateNNReal τ y) ∧
  ∀ M M', 0 < M' → M ∣ M' → (thetaForms M : Set (CoordinateFamily g → ℂ)) ⊆ thetaForms M' ∧ diagonal_equalizer_stable g M' ≤ diagonal_equalizer_stable g M
def DefiningMatrixHeightBound : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → F.ImportedModel (siegelProof g) (thetaConstantAtLevel M) 𝒯
def LieDomainAlgebraicityAndIrreducibility : Prop := ∀ g M 𝒯, GradingRep g M 𝒯 → LieDomainAlgebraicityAtLevel g M ∧ ∀ (𝔩 : Lie g) τ, TorsionMatrixCompatibility 𝔩 τ → ∀ f ∈ thetaForms M, ∀ f' ∈ thetaForms M,
  (∀ x ∈ lieLocus 𝔩 τ, f x * f' x = 0) → (∀ x ∈ lieLocus 𝔩 τ, f x = 0) ∨ ∀ x ∈ lieLocus 𝔩 τ, f' x = 0
theorem SliceDimensionReduction (h : FrobeniusGradingExists) (h' : LieDomainAlgebraicityAndIrreducibility) : ThetaAlgebraicityFromTorsion := fun g =>
  let ⟨M₀, h₀, h₁⟩ := h g
  ⟨M₀, h₀, fun M a b => let ⟨𝒯, h₂⟩ := h₁ M a b; (h' g M 𝒯 h₂).1⟩
def ArithmeticComputability : Prop := ∀ g σ (τ τ' : CoordinateFamily g) u, GaloisCompatibleData σ τ τ' u →
  (∃ u', GaloisCompatibleData σ.symm τ' τ u' ∧ ∀ N, 0 < N → CongruentMod N (u' N * u N) 1 ∧ CongruentMod N (u N * u' N) 1 ∧
    ∀ x x', IsConjugateAtLevel σ u N x x' ↔ IsConjugateAtLevel σ.symm u' N x' x) ∧
  ∀ (γ : SubFamily g) τ'' u'', GaloisCompatibleData σ (act2 γ.1 τ) τ'' u'' → ∃ β : SubFamily g, τ'' = act2 β.1 τ' ∧
    ∀ N, 0 < N → CongruentMod N (u'' N * γ.1) (β.1 * u N)
def PointMorphisms : Prop := ∀ g σ (τ τ' : CoordinateFamily g) u (M N : ℕ), GaloisCompatibleData σ τ τ' u → 0 < N → 2 * M ^ 2 ∣ N →
  F.IsZeroLocusCorrespondence (siegelProof g) (thetaForms M) (IsConjugateAtLevel σ u N)
def LevelFourPeriodicVectorsFixed : Prop := ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (T : Matrix κ κ ℤ) (v : κ → ℤ) (n : ℕ),
  (∀ i j, (4 : ℤ) ∣ (T - 1) i j) → 0 < n → (T ^ n) *ᵥ v = v → T *ᵥ v = v
def hTwoLeC : Prop := ∀ g (𝔩 : Lie g) τ (β : SubFamily g), IsMinimalLie 𝔩 τ → act2 β.1 '' lieLocus 𝔩 τ = lieLocus 𝔩 τ → HasBoundedDuplicationModel (intToRat β.1) 𝔩 𝔩 ∧
  (CongruentMod 4 β.1 1 ∨ CongruentMod 4 β.1 (-1) → ∀ z : MatrixFamily g ℚ, (∀ A ∈ 𝔩, z * A = A * z) → intToRat β.1 * z = z * intToRat β.1)
def IntegralKernelLifting : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (L : Matrix κ' κ ℤ), ∃ D : ℕ, 0 < D ∧
  ∀ (N : ℕ) (x : κ → ℤ), (∀ i, ((D * N : ℕ) : ℤ) ∣ (L *ᵥ x) i) → ∃ y, L *ᵥ y = 0 ∧ ∀ j, (N : ℤ) ∣ x j - y j
def FieldEmbeddingTransfer : Prop := ∀ g (u : ℕ → MatrixFamily g ℤ), (∀ N N', 0 < N' → N ∣ N' → CongruentMod N (u N) (u N')) →
  (∀ N, 0 < N → ∃ v, CongruentMod N (u N * v) 1) → ∀ U U' : Submodule ℚ (MatrixFamily g ℚ), IsModularlyIntertwined u U U' →
    Module.finrank ℚ U ≤ Module.finrank ℚ U' ∧
    (∀ subspace4 : Submodule ℚ (MatrixFamily g ℚ), IsModularlyIntertwined u U subspace4 → IsModularlyIntertwined u U (U' ⊓ subspace4 : Submodule ℚ (MatrixFamily g ℚ))) ∧
    IsModularlyIntertwined u (Submodule.span ℚ {C | ∃ A ∈ U, ∃ B ∈ U, C = A * B - B * A} : Submodule ℚ (MatrixFamily g ℚ))
      (Submodule.span ℚ {C | ∃ A ∈ U', ∃ B ∈ U', C = A * B - B * A} : Submodule ℚ (MatrixFamily g ℚ))
def DiagonalAbsoluteValueEstimates : Prop := ∀ g M ρ (x' x : CoordinateFamily g) u (𝔩 : Lie g) τ₀ (B : Set (CoordinateFamily g)), AdmissibleLevel g M → GaloisCompatibleData ρ x' x u → TorsionMatrixCompatibility 𝔩 τ₀ →
  x' ∈ B → IsIrreducibleAtLevelMultiples M B → (∀ τ' ∈ B, ∃ τ ∈ orbitSet (diagonal_equalizer_stable g M) (lieLocus 𝔩 τ₀), IsConjugateAtLevel ρ u (2 * M ^ 2) τ' τ) →
    ∃ γ ∈ diagonal_equalizer_stable g M, x ∈ act2 γ.1 '' lieLocus 𝔩 τ₀ ∧ MapsIntoAtAllLevels ρ u B (act2 γ.1 '' lieLocus 𝔩 τ₀)
def ValuativeCertificate : Prop := ∀ g M 𝒯 ρ (x' x : CoordinateFamily g) u (𝔩 liePrime : Lie g) (B : Set (CoordinateFamily g)), GradingRep g M 𝒯 → GaloisCompatibleData ρ x' x u →
  IsMinimalLie 𝔩 x → GeneralPosition2 (lieLocus 𝔩 x) x → x' ∈ B → MapsIntoAtAllLevels ρ u B (lieLocus 𝔩 x) → IsMinimalLie liePrime x' → IsMonotoneSubadditive M B liePrime → IsModularlyIntertwined u liePrime 𝔩
def growthStatement : Prop := ∀ g M ρ (y' y : CoordinateFamily g) u₀ (𝔩 : Lie g) τ₀, AdmissibleLevel g M → IrreducibleLieLiftAtLevel g M → GaloisCompatibleData ρ y' y u₀ → IsMinimalLie 𝔩 τ₀ →
  ∃ (liePrime : Lie g) (x' x : CoordinateFamily g) (u : ℕ → MatrixFamily g ℤ), IsMinimalLie liePrime x' ∧ GeneralPosition2 (lieLocus 𝔩 τ₀) x ∧ GaloisCompatibleData ρ x' x u ∧ IsModularlyIntertwined u liePrime 𝔩 ∧
    F.relImage (flip (IsConjugateAtLevel ρ u₀ (2 * M ^ 2))) (orbitSet (diagonal_equalizer_stable g M) (lieLocus 𝔩 τ₀)) ⊆ orbitSet (diagonal_equalizer_stable g M) (lieLocus liePrime x')
def ConjugateSubvarietyExistence : Prop := ∀ g M σ (τ τ' : CoordinateFamily g) u (𝔩 : Lie g), AdmissibleLevel g M → IrreducibleLieLiftAtLevel g M → GaloisCompatibleData σ τ τ' u → IsMinimalLie 𝔩 τ →
  ∃ liePrime : Lie g, IsMinimalLie liePrime τ' ∧ Module.finrank ℚ liePrime = Module.finrank ℚ 𝔩 ∧ hFinMod liePrime τ' = hFinMod 𝔩 τ ∧
    MapsIntoAtAllLevels σ u (lieLocus 𝔩 τ) (lieLocus liePrime τ')
def ConjugateSubvarietyRigidity : Prop := ∀ g M σ (τ τ' : CoordinateFamily g) u (𝔩 liePrime : Lie g), AdmissibleLevel g M → IrreducibleLieLiftAtLevel g M → GaloisCompatibleData σ τ τ' u → IsMinimalLie 𝔩 τ →
  IsMinimalLie liePrime τ' → Module.finrank ℚ liePrime = Module.finrank ℚ 𝔩 → MapsIntoAtAllLevels σ u (lieLocus 𝔩 τ) (lieLocus liePrime τ') → IsModularlyIntertwined u 𝔩 liePrime ∧
    ∀ τ₁ ∈ lieLocus 𝔩 τ, ∃ τ₁' ∈ lieLocus liePrime τ', ∃ u₁, GaloisCompatibleData σ τ₁ τ₁' u₁ ∧ ∀ N, 0 < N → ∃ γ : SubFamily g,
      CongruentMod 4 γ.1 1 ∧ act2 γ.1 '' lieLocus liePrime τ' = lieLocus liePrime τ' ∧ CongruentMod N (u₁ N) (γ.1 * u N)
def InertiaFiniteness : Prop := ∀ g σ (τ τ' : CoordinateFamily g) u, GaloisCompatibleData σ τ τ' u → IsSpecialPoint τ → IsSpecialPoint τ'
def GaloisTransportReduction : Prop := FrobeniusGradingExists → PrimeFiltrationFamily → LocalUniformization → SubvarietyBasicProperties → MinimalLieDomainProperties → BlockLieProducts → SpecialPointCountabilityAndDensity → SpecialPointsCountableRigid → ArithmeticComputability → FieldEmbeddingTransfer → ConjugateSubvarietyExistence → ConjugateSubvarietyRigidity → InertiaFiniteness → GaloisTransportOfLieDomains

end Siegel2
