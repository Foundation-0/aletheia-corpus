/- Reading edition
States interfaces for cone closure definability, descent of optimal sets to finite-index
subgroups, finiteness of optimal subvarieties with bounded complexity, and the final
assembly implication.
-/

import P.SpecialSubvarieties.E.EffectiveShimuraModelDefinitions
import P.SpecialSubvarieties.S.SymplecticGrowthComponentBounds

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.Q
open Matrix PureShimura2 MixedShimura3 MixedShimura3.MixedDatum MvPolynomial
open PureShimuraBounds2 (ScaleAtLeast65536 A MonotoneWithAckermannLowerBound StrongGrowth coeffBound2)
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (coordForm)
def complementDigitSum {P κ : Type} [Fintype κ] (Θ : P → κ → ℂ) (R : ℕ) (W : Set P) : Prop := coeffBound2 R fun z => ∃ p ∈ W, NonzeroScalarProportional (Θ p) z
def ConeClosureDefinability : Prop := ∀ (κ : Type) [Fintype κ] R, ScaleAtLeast65536 R → Fintype.card κ ≤ R →
  (∀ η (𝓔 : Set (MvPolynomial (Option κ) ℤ)), HasBoundedAnnihilatingPolynomial R η → (∀ P ∈ 𝓔, SizeAtMost2 R P) →
    coeffBound2 (A 9 R) fun x : κ → ℂ => ∀ P ∈ 𝓔, ∀ s : ℂ, s ≠ 0 → aeval (fun o => o.elim η (s • x)) P = 0) ∧
  ∀ C : (κ → ℂ) → Prop, coeffBound2 R C → ∃ η, HasBoundedAnnihilatingPolynomial (A 20 R) η ∧ ∃ 𝓔 : Set (MvPolynomial (Option κ) ℤ), (∀ P ∈ 𝓔, SizeAtMost2 (A 20 R) P) ∧
    ∀ x, (∀ P ∈ 𝓔, aeval (fun o => o.elim η x) P = 0) ↔ ∀ f : MvPolynomial κ ℂ, (∀ y, C y → eval y f = 0) → eval x f = 0
def OptimalSubgroupDescent : Prop := forAllPeriodPoints fun _ D μ₀ => ∀ Λ Γ V, Λ ≤ Γ → MixedShimura3.IsArithmeticSubgroup D μ₀ Λ → MixedShimura3.IsArithmeticSubgroup D μ₀ Γ →
  MixedShimura2.Closed2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ) V → MixedShimura2.Closed2 (hermitianDomain2 D μ₀) (forms2 D.trivialValue2 μ₀ Λ) V ∧
    ∀ W, OptimalWithin2 D μ₀ Γ V W → ∃ 𝒲 : Set (Set _), (∀ W₀ ∈ 𝒲, OptimalWithin2 D.trivialValue2 μ₀ Λ V W₀) ∧ W = Set.sUnion 𝒲
variable (F : ℕ → ℕ) (S : Scheme2)
def HasEqualityFactorization : Prop := ∀ g r M R (B : MixedDatum g), ZilberPink3.logT 9 g M → ZilberPink3.layeredSizeAtMost g r M R → IsBoundedContext B R → let Θ := stateAt (MixedShimura2.co M) ((S.C B.D).θ M)
  (∀ (l : B.L r) x, IsAdmissibleExtension l x → MixedDatum.SizeAtMost2 l R → complementDigitSum Θ (F R) (levelOrbit M (pairedLocus l x))) ∧ ∀ V, Siegel2.F.Closed2 (B.X r) (coordForm Θ) V → complementDigitSum Θ R V →
    {W | Siegel2.F.Optimal2 (B.X r) (coordForm Θ) (SpecialSet2 M ⊥) V W}.Finite ∧ {W | Siegel2.F.Optimal2 (B.X r) (coordForm Θ) (SpecialSet2 M ⊥) V W}.ncard ≤ F R ∧
      ∀ W, Siegel2.F.Optimal2 (B.X r) (coordForm Θ) (SpecialSet2 M ⊥) V W → complementDigitSum Θ (F R) W
def FinitenessFromBounds : Prop := RationalPeriodMapAtLevel → ZilberPinkAssembly (fun F S => embeddingFactorizationBound F S ∧ WeaklySpecialComplexity F S ∧ LiftedFinitenessCount F S) HasEqualityFactorization
def RationalImageAndCanonicalHeightBound : Prop := forAllCoordinateEmbeddings fun n D μ₀ g r B _ e => ∀ R M Λ, separatedImageBound e R → ZilberPink3.logT 9 g M → M ≤ R → e.IsLevelCompatible M Λ → ∀ μ₁ ∈ hermitianDomain2 D μ₀, ∃ k ≤ F R,
  ∃ (χ : MixedShimura2.PreservesUpper g r M × Fin ((S.C B.D).r M) → Vec2 n ℚ) (f : _ → MixedShimura3.Frame2 D μ₀ → ℂ), (∀ i, HeightAtMost2 (F R) (χ i) ∧ IsForm2 D μ₀ Λ k (χ i) (f i)) ∧
    ∀ μ Y, IsAdaptedFrame2 D μ₀ μ Y → ∃ s : ℂ, (μ = μ₁ → s ≠ 0) ∧ ∀ i, f i Y = s * stateAt (MixedShimura2.co M) ((S.C B.D).θ M) (e.σ μ) i
def uniformGeneralTypeBound : Prop := forAllCoordinateEmbeddings fun _ _ _ g _ _ _ e => ∀ R N M Λ, separatedImageBound e R → ZilberPink3.logT 9 g M → N * (F R).factorial ∣ M → e.IsLevelCompatible M Λ →
  ∀ γ ∈ Λ, ∀ i j, (N : ℤ) ∣ (γ.1 - 1) i j
def sizeBoundSupClosure : Prop := forAllCoordinateEmbeddings fun _ D μ₀ _ _ _ _ e => ∀ R (U : RationalSubspace _), separatedImageBound e R → (∀ x ∈ U, ∀ y ∈ U, ad D.L ℚ x *ᵥ y ∈ U) →
  U ≤ Submodule.span ℚ {x ∈ U | HeightAtMost2 R x} → (domain2 D μ₀ U).Nonempty → MixedDatum.SizeAtMost2 (e.hLabelCoord U) (F R)
def FinalAssemblyImplication : Prop := ConeClosureDefinability → OptimalSubgroupDescent → RationalPeriodMapAtLevel → GrowthDataFromUniform → ∀ F S, MonotoneWithAckermannLowerBound F → (∀ R, ScaleAtLeast65536 R → F R ≤ ack 23 R) → PureShimuraBounds2.ExplicitInequalities2 F S →
  boundedFactorizationOnMinimalSpaces F → CompatibleLevelSubgroup F → EmbeddingUniformBounds F S → HasEqualityFactorization F S → RationalImageAndCanonicalHeightBound F S → uniformGeneralTypeBound F → sizeBoundSupClosure F → EffectiveMixedShimuraModelForm
end ShimuraComponentBounds.Q
