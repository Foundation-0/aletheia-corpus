/- Reading edition
Defines a special point system with a period map, special sets, closure and arithmetic
orbit hypotheses, plus related dimensions, ultralimit relations, correspondences, a core
inequality, and transcendence-lifting and finiteness properties.
-/

import P.MixedShimura.O.OptimalSubvarietyFinitenessStatements

set_option autoImplicit false
noncomputable section
namespace MixedShimura3
open MvPolynomial Filter Siegel2.F
open MixedShimura2 (growthRate kerFixedField IsRatioAlgebraic)

structure SpecialPointSystem : Type 1 where
  A : Type
  κ : Type
  [fin : Fintype κ]
  X : Set A
  θ : A → κ → ℂ
  𝒯 : Finset (Finset κ)
  SpecialSet2 : Set A → Prop
  sp : A → Set A
  KernelTestBounds : Set A → ℕ → Prop
  ζ : ℂ
  Id : ℕ → A → Prop
  model : ImportedModel X θ 𝒯
  spec : Spec X θ SpecialSet2 sp KernelTestBounds ζ
  alg : IsAlgebraic ℚ ζ
  orbit : largeCountForcesFamily X θ sp KernelTestBounds
  arith : ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K → Closed2 X (formsOver θ K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V,
    BoundedAlgebraicDegree K d (θ p) → ¬ IsOptimalAt X θ sp V p → KernelTestBounds (sp p) (c * d ^ k) ∨
      ∃ (σ : ℂ ≃+* ℂ) (p' : A), (∀ a ∈ K, σ a = a) ∧ GaloisRelated X θ σ p p' ∧ Id c p'
attribute [instance] SpecialPointSystem.fin
namespace SpecialPointSystem
variable (S S' : SpecialPointSystem)
abbrev complexDimension2 (W : Set S.A) : ℕ := dim S.X (coordForm S.θ) W
def sd (p : S.A) : ℕ := S.complexDimension2 (S.sp p)
def thetaRatioTrDeg (p : S.A) : ℕ := growthRate AlgNumbers (S.θ p)
def HasTaggedMatrixLimit (K : Subfield ℂ) (𝒰 : Ultrafilter ℕ) (p : ℕ → S.A) (q : S.A) : Prop :=
  q ∈ S.X ∧ ∀ f ∈ formsOver S.θ K, f q = 0 ↔ ∀ᶠ m in (𝒰 : Filter ℕ), f (p m) = 0
structure IsTranslationBound where
  R : S.A → S'.A → Prop
  lam : ℕ
  mem : ∀ p p', R p p' → p ∈ S.X ∧ p' ∈ S'.X ∧ IsRatioAlgebraic AlgNumbers (S.θ p) (S'.θ p') ∧ S.sd p ≤ S'.sd p' + lam ∧
    S'.sd p' + growthRate (kerFixedField AlgNumbers (S'.θ p')) (S.θ p) ≤ S.sd p
  cl : ∃ 𝓡 : Set (MvPolynomial (S.κ ⊕ S'.κ) ℂ), (∀ f ∈ 𝓡, MixedShimura2.Over AlgNumbers f) ∧ ∀ p ∈ S.X, ∀ p' ∈ S'.X, ∀ a b : ℂ, a ≠ 0 → b ≠ 0 →
    ((∀ f ∈ 𝓡, eval (Sum.elim (a • S.θ p) (b • S'.θ p')) f = 0) ↔ R p p')
def Core : Prop := ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → S.A) q, (∀ m, p m ∈ S.X) → S.HasTaggedMatrixLimit AlgNumbers 𝒰 p q →
  ∀ᶠ m in (𝒰 : Filter ℕ), S.sd q + S.thetaRatioTrDeg (p m) ≤ S.sd (p m) + S.thetaRatioTrDeg q
end SpecialPointSystem
variable {ι : Type} (S : ι → SpecialPointSystem) (a : ι)
def boundedThetaComparisonData : Prop := ∀ V, Closed2 (S a).X (formsOver (S a).θ AlgNumbers) V → Subvariety2 (S a).X (coordForm (S a).θ) V →
  ∃ (n : ℕ) (b : Fin n → ι) (R : ∀ i, (S a).IsTranslationBound (S (b i))), ∀ p ∈ V, 0 < (S a).thetaRatioTrDeg p → ∃ i p' W,
    Subvariety2 (S a).X (coordForm (S a).θ) W ∧ p ∈ W ∧ W ⊆ V ∧ (∀ w ∈ W, (R i).R w p') ∧ (S (b i)).thetaRatioTrDeg p' = 0 ∧ 0 < (S a).complexDimension2 W ∧
      (S (b i)).sd p' + (R i).lam + (S a).thetaRatioTrDeg p ≤ (S a).sd p + (S a).complexDimension2 W
def Special2 : Prop := ∃ (J : Type) (b : J → ι) (R : ∀ j, (S a).IsTranslationBound (S (b j))) (G : ∀ j, (S a).A → (S (b j)).A → Prop)
  (n : J → ℕ) (N : ℕ), (∃ j, ∀ p ∈ (S a).X, ∃ p', G j p p') ∧ ∀ j, n j ≤ N ∧
    (∀ p p', G j p p' → (R j).R p p' ∧ (S (b j)).sd p' + (R j).lam ≤ (S a).sd p) ∧
    (∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ p p' p₁ p₁', G j p p' → GaloisRelated (S a).X (S a).θ σ p p₁ →
      GaloisRelated (S (b j)).X (S (b j)).θ σ p' p₁' → G j p₁ p₁') ∧
    ∀ c, ∃ F : Finset J, ∀ p p', G j p p' → (S (b j)).Id c p' → ∃ j' ∈ F, n j < n j' ∧ ∃ p'', G j' p p''
def limitExtension : Prop := ∀ (n : ℕ) (κ : Fin n → ℂ) (K : Subfield ℂ), AlgebraicIndependent ℚ κ → IsAlgClosed K → (∀ j, κ j ∈ K) →
  (∀ t ∈ K, IsAlgebraic (Subfield.closure (Set.range κ)) t) → ∃ (b : ι) (e : ℕ → (S a).A → (S b).A),
    (∀ p ∈ (S a).X, (∀ k, e k p ∈ (S b).X ∧ (S b).thetaRatioTrDeg (e k p) = growthRate K ((S a).θ p) + n ∧ (S b).sd (e k p) ≤ (S a).sd p + n) ∧
      ∃ k, (S b).sd (e k p) = (S a).sd p + n) ∧
    ∀ (𝒰 : Ultrafilter ℕ) (p : ℕ → (S a).A), (∀ m, p m ∈ (S a).X) →
      ∃ q, (S a).HasTaggedMatrixLimit K 𝒰 p q ∧ ∀ k, (S b).HasTaggedMatrixLimit AlgNumbers 𝒰 (fun m => e k (p m)) (e k q)
def uniformLevelBound : Prop := ∀ (ι : Type) (S : ι → SpecialPointSystem), (∀ a, boundedThetaComparisonData S a ∧ Special2 S a) → ∀ a, (S a).Core
def optFiniteOfCoreAndLift : Prop := ∀ (ι : Type) (S : ι → SpecialPointSystem) a, (∀ a, (S a).Core) → limitExtension S a → OptFinite2 (S a).X (coordForm (S a).θ) (S a).SpecialSet2
end MixedShimura3
