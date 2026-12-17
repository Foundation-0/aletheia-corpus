/- Reading edition
Defines the Prop-valued interfaces linking rational Lie embeddings of parabolic algebras
to Hermitian domains. These cover period parametrizations, arithmetic subgroups, frames,
transfer of special sets, and a symmetric-coordinate determinant identity.
-/

import P.Shimura.M.MixedShimuraFrameFormsAndEmbeddings
import P.MixedShimura.H.HypothesisBundlesAndAssembly

set_option autoImplicit false
noncomputable section
namespace MixedShimura3.FinalAssembly
open Matrix Complex PureShimura2
open Siegel2 (MatrixFamily CoordinateFamily SubFamily intToRat periodGraphQuotient periodGraphInclusion)
open MixedShimura2 (siegelBlockMatrices hSignSq tau2 low)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def HasArithmeticDomainModel : Prop := MixedShimura2.consistentBlockSum fun g r M 𝔲 𝒟 => ∃ (n : ℕ) (D : ActionCompatibilityData n) (μ₀ : Vec2 n ℂ) (Γ : Subgroup (IntGL n)) (ε : CoordinateFamily (g + r) → Vec2 n ℂ),
  μ₀ ∈ periodPoints2 D ∧ IsArithmeticSubgroup D μ₀ Γ ∧ Set.BijOn ε (siegelBlockMatrices g r) (hermitianDomain2 D μ₀) ∧ complexDimension2 D μ₀ = (g + r) * (g + r + 1) / 2 ∧
  (∀ T ∈ siegelBlockMatrices g r, ∀ T' ∈ siegelBlockMatrices g r, Eqv D Γ (ε T) (ε T') ↔ T' ∈ Siegel2.orbitSet (MixedShimura2.degree_closure_realization g r M) (MixedShimura2.lieLocus (MixedShimura2.modular_uniform_below_budget g 𝔲) T)) ∧
  (∀ W ⊆ siegelBlockMatrices g r, MixedShimura2.Closed2 (siegelBlockMatrices g r) 𝒟.coordForm W ↔ MixedShimura2.Closed2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ) (ε '' W)) ∧
  (∀ S, 𝒟.SpecialSet2 S → S ⊆ siegelBlockMatrices g r ∧ IsSpecialSet D μ₀ Γ (ε '' S)) ∧ ∀ S', IsSpecialSet D μ₀ Γ S' → ∃ S, 𝒟.SpecialSet2 S ∧ ε '' S = S'

section
variable {n g r : ℕ} (𝔲 : MixedShimura2.Sub r) (D : ActionCompatibilityData n) (ρ : Vec2 n ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ)
structure RepresentationData : Prop where
  inj : Function.Injective ρ
  mem_range_ev_iff_is_symm : ∀ A, MixedShimura2.IsParabolicInfinitesimal A ↔ ∃ x, ρ x = A
  int : ∀ x, (∃ b, x = matrixCentralizer b) ↔ ∃ B, ρ x = intToRat B
  monoElt : ∀ x y, ρ (ad D.L ℚ x *ᵥ y) = ρ x * ρ y - ρ y * ρ x
  w : ρ D.w = -MixedShimura2.lowerRightBlock2 g r
  u : (∀ S ∈ 𝔲, S.IsSymm) ∧ ∀ x, x ∈ D.u ↔ ρ x ∈ MixedShimura2.modular_uniform_below_budget g 𝔲
def growthRate (K : Type) [Field K] : Vec2 n K →ₗ[K] MatrixFamily (g + r) K :=
  Fintype.linearCombination K fun i => (ρ (Pi.single i 1)).map Rat.cast
def IsSiegelLift (T : CoordinateFamily (g + r)) (μ : Vec2 n ℂ) : Prop := T ∈ siegelBlockMatrices g r ∧ MixedShimura2.inducedMap T = (2 * I) • growthRate ρ ℂ μ
def IsSymplecticIntertwiner (K : Type) [Field K] (p : MatrixFamily (g + r) K) (a : SquareMatrix n K) : Prop := p ∈ symplecticGroup (Fin (g + r)) K ∧
  (∀ j, p *ᵥ low K g j = low K g j) ∧ ∀ x, growthRate ρ K (a *ᵥ x) * p = p * growthRate ρ K x
def SubgroupsCorrespond (Λ : Subgroup (SubFamily (g + r))) (Γ : Subgroup (IntGL n)) : Prop :=
  (∀ γ ∈ Γ, ∃ β ∈ Λ, IsSymplecticIntertwiner ρ ℚ (intToRat β.1) (γ.1.map Int.cast)) ∧ ∀ β ∈ Λ, ∃ γ ∈ Γ, IsSymplecticIntertwiner ρ ℚ (intToRat β.1) (γ.1.map Int.cast)
end
def ForAllThetaCoordinateModels (Q : ∀ {n g r : ℕ}, MixedShimura2.Sub r → ActionCompatibilityData n → (Vec2 n ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ) → CoordinateFamily (g + r) → Vec2 n ℂ → Prop) : Prop :=
  ∀ n g r 𝔲 D ρ T₀ μ₀, RepresentationData 𝔲 D ρ → IsSiegelLift ρ T₀ μ₀ → @Q n g r 𝔲 D ρ T₀ μ₀

def HasRationalLieModels : Prop := ∀ g r (𝔲 : MixedShimura2.Sub r), (∀ S ∈ 𝔲, S.IsSymm) → ∃ (n : ℕ) (D : ActionCompatibilityData n) (ρ : Vec2 n ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ), RepresentationData 𝔲 D ρ
def ScalarExtendedLieEmbedding : Prop := ∀ n g r (𝔲 : MixedShimura2.Sub r) (D : ActionCompatibilityData n) (ρ : Vec2 n ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ), RepresentationData 𝔲 D ρ →
  ∀ (K : Type) [Field K] [CharZero K], Function.Injective (growthRate ρ K) ∧
    (∀ A, (∃ x, growthRate ρ K x = A) ↔ ∃ c a v S, Siegel2.IsInfinitesimallySymplectic a ∧ S.IsSymm ∧ A = MixedShimura2.toSubmodule2 c a v S) ∧
    (∀ x y, growthRate ρ K (ad D.L K x *ᵥ y) = growthRate ρ K x * growthRate ρ K y - growthRate ρ K y * growthRate ρ K x) ∧
    (∀ x, x ∈ inducedMap D.L D.w K 0 ↔ ∃ c a, growthRate ρ K x = MixedShimura2.toSubmodule2 c a 0 0) ∧ (∀ x, x ∈ inducedMap D.L D.w K 1 ↔ ∃ v, growthRate ρ K x = MixedShimura2.toSubmodule2 0 0 v 0) ∧
    ∀ x, x ∈ inducedMap D.L D.w K 2 ↔ ∃ S, growthRate ρ K x = MixedShimura2.toSubmodule2 0 0 0 S
def DomainPointsHaveHermitianLifts : Prop := ForAllThetaCoordinateModels fun _ D ρ _ μ₀ => μ₀ ∈ periodPoints2 D ∧ ∀ μ, μ ∈ hermitianDomain2 D μ₀ ↔ ∃ T, IsSiegelLift ρ T μ
def AutomorphismOrbitCompatibility : Prop := ForAllThetaCoordinateModels fun _ D ρ T₀ μ₀ => (∀ p a, IsSymplecticIntertwiner ρ ℝ p a → IsAut2 D μ₀ a) ∧
  (∀ T μ, IsSiegelLift ρ T μ → (hSignSq T).map im = (hSignSq T₀).map im → ∃ p a, IsSymplecticIntertwiner ρ ℝ p a ∧ a.map ofReal *ᵥ μ = μ₀) ∧
  ∀ a, IsAut2 D μ₀ a → ∀ T μ T', IsSiegelLift ρ T μ → IsSiegelLift ρ T' (a.map ofReal *ᵥ μ) → (hSignSq T').map im = (hSignSq T).map im
def sourceThreeBounds : Prop := ForAllThetaCoordinateModels fun {_ g r} _ D ρ _ μ₀ => ∀ Λ : Subgroup (SubFamily (g + r)), (∀ β ∈ Λ, MixedShimura2.FixesLowVectors β) →
  (∃ G : Finset (SubFamily (g + r)), ∀ β, MixedShimura2.FixesLowVectors β → ∃ β' ∈ G, MixedShimura2.FixesLowVectors β' ∧ β'⁻¹ * β ∈ Λ) → ∃ Γ, IsArithmeticSubgroup D μ₀ Γ ∧ SubgroupsCorrespond ρ Λ Γ
def SymmetricCoordinateDeterminant : Prop := ∀ (G N : ℕ) (l : CoordinateFamily G →ₗ[ℂ] Vec2 N ℂ) (l' : Vec2 N ℂ →ₗ[ℂ] CoordinateFamily G), (∀ w, l (l' w) = w ∧ (l' w).IsSymm) →
  (∀ S : CoordinateFamily G, S.IsSymm → l' (l S) = S) → N = G * (G + 1) / 2 ∧ ∀ d : CoordinateFamily G,
    (Matrix.of fun i => l (dᵀ * l' (Pi.single i 1) * d)).det ^ 2 = d.det ^ (2 * (G + 1))
def PolynomialGrowthBound2 : Prop := ∀ g M, ∃ (C : ℝ) (N : ℕ), ∀ τ ∈ Siegel2.siegelProof g, ‖Siegel2.thetaConstantAtLevel M τ‖ ≤ C * (1 + ∑ i, ∑ j, |Siegel2.hcLe2 τ i j|) ^ N
def AnalyticFrameCoordinates : Prop := ForAllThetaCoordinateModels fun {n g r} _ D ρ _ μ₀ => complexDimension2 D μ₀ = (g + r) * (g + r + 1) / 2 ∧
  ∃ (B : CoordinateFamily (g + r) → Frame2 D μ₀) (t : Frame2 D μ₀ → Fin (g + r) → Fin (g + r) → ℂ),
    Differentiable ℂ (fun T : Fin (g + r) → Fin (g + r) → ℂ => B (Matrix.of T)) ∧ (∀ F, (Matrix.of (t F)).IsSymm) ∧
    ∀ T μ, IsSiegelLift ρ T μ → IsAdaptedFrame2 D μ₀ μ (B T) ∧ (∀ F, IsAdaptedFrame2 D μ₀ μ F → Matrix.of (t F) = T ∧ AnalyticAt ℂ t F) ∧
      ∀ p (a : SquareMatrix n ℂ) T', IsSymplecticIntertwiner ρ ℂ p a → IsSiegelLift ρ T' (a *ᵥ μ) → ∃ (d : CoordinateFamily (g + r)) (y : SquareMatrix (complexDimension2 D μ₀) ℂ), p * periodGraphInclusion T = periodGraphInclusion T' * d ∧
        d.det ≠ 0 ∧ (d = 1 → y = 1) ∧ y.det ^ 2 = d.det ^ (2 * (g + r + 1)) ∧ aᵀ * Matrix.of (B T') * y = Matrix.of (B T)
def ForAllGaloisExtensions (Q : ∀ {n g r : ℕ} (_M : ℕ) (𝔲 : MixedShimura2.Sub r), ActionCompatibilityData n → (Vec2 n ℚ →ₗ[ℚ] MatrixFamily (g + r) ℚ) → Vec2 n ℂ → Subgroup (IntGL n) → Prop) : Prop :=
  ForAllThetaCoordinateModels fun {n g r} 𝔲 D ρ _ μ₀ => ∀ M c 𝒯 Γ, MixedShimura2.Good g M c 𝒯 → SubgroupsCorrespond ρ (MixedShimura2.degree_closure_realization g r M) Γ → @Q n g r M 𝔲 D ρ μ₀ Γ
def PointMorphisms : Prop := ForAllGaloisExtensions fun {_ g r} M _ D ρ μ₀ Γ => ∀ F ∈ forms2 D μ₀ Γ,
  MixedShimura2.Closed2 (siegelBlockMatrices g r) (Siegel2.F.coordForm (MixedShimura2.co M)) {T | ∃ μ, IsSiegelLift ρ T μ ∧ F μ = 0}
def hTwoLeC : Prop := ForAllGaloisExtensions fun {_ g r} M 𝔲 D ρ μ₀ _ => ∀ 𝒟 : MixedShimura2.AsympMonotone g r M 𝔲, ∀ f ∈ 𝒟.coordForm, ∃ F ∈ polynomialGrowthFunctions D μ₀, ∀ T μ, IsSiegelLift ρ T μ → F μ = f T
def BoundedDefiningMatrices : Prop := ForAllGaloisExtensions fun {_ g r} M 𝔲 D ρ μ₀ Γ =>
  (∀ T μ μ', IsSiegelLift ρ T μ → (Eqv D Γ μ μ' ↔ ∃ T' ∈ Siegel2.orbitSet (MixedShimura2.degree_closure_realization g r M) (MixedShimura2.lieLocus (MixedShimura2.modular_uniform_below_budget g 𝔲) T), IsSiegelLift ρ T' μ')) ∧
  ∀ S', IsSpecialSet D μ₀ Γ S' ↔ ∃ 𝔥 T, MixedShimura2.IsAdmissibleExtension 𝔥 T ∧ MixedShimura2.modular_uniform_below_budget g 𝔲 ≤ 𝔥 ∧
    S' = {μ | ∃ T' ∈ Siegel2.orbitSet (MixedShimura2.degree_closure_realization g r M) (MixedShimura2.lieLocus 𝔥 T), IsSiegelLift ρ T' μ}

end MixedShimura3.FinalAssembly
