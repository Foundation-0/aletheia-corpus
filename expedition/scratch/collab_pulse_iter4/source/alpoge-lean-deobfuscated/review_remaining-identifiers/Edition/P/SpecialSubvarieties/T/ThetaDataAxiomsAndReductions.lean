/- Reading edition
Defines Siegel coefficient tests, Jacobi-type coefficient data, weight forms, bounded
representations and the branch reduction statements linking these analytic inputs to the
final height conclusions.
-/

import P.SpecialSubvarieties.S.SymplecticGrowthComponentBounds
import P.Shimura.F.FramePolynomialsAndPeriodCoordinates

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds.IsProductDecomp
open Matrix Complex PureShimura2 MixedShimura3 MixedShimura3.MixedDatum MvPolynomial Filter Topology
open Siegel2 (CoordinateFamily NonzeroScalarProportional)
open MixedShimura2 (co siegelBlockMatrices hSignSq PreservesUpper)
open GrowthBounds (CoordDual E ScaleAtLeast65536)
open PureShimura2.EntrywiseAnalyticAt (blockMinGram domainActionMatrix)

def hDependsY {g r : ℕ} (T : CoordinateFamily (g + r)) : ℝ := ((MixedShimura2.tau2 T).map im).det
structure ModularFormData (g r M a b : ℕ) : Prop where
  law : 0 < a ∧ ∀ β ∈ MixedShimura2.degree_closure_realization g r M, MixedShimura2.FixesLowVectors β ∧ ∀ T ∈ siegelBlockMatrices g r, ∃ s : ℂ, co M (Siegel2.act2 β.1 T) = s • co M T ∧
    s ^ (2 * a) = (Siegel2.den β.1 T).det ^ a
  low : ∃ C : ℝ, ∀ T ∈ siegelBlockMatrices g r, 1 ≤ C * (‖co M T‖ ^ 4 * hDependsY T)
  tagCoordMap : ∀ T₁ ∈ siegelBlockMatrices g r, ∃ k ≤ b, ∃ h : MvPolynomial (PreservesUpper g r M) ℂ, h.IsHomogeneous k ∧ eval (co M T₁) h ≠ 0 ∧ ∃ C : ℝ,
    ∀ T ∈ siegelBlockMatrices g r, ∀ i j, Real.exp |(hSignSq T i j).im| * ‖eval (co M T) h‖ ≤ C * ‖co M T‖ ^ k
  cusp_of_orders_11223 : ∀ T₁ ∈ siegelBlockMatrices g r, ∃ U : Finset (Siegel2.LayeredIndex g M), U.card ≤ b ∧ ∏ c ∈ U, co M T₁ (none, c) ≠ 0 ∧ ∀ (m : ℕ) (A : ℝ), ∃ C : ℝ,
    ∀ T ∈ siegelBlockMatrices g r, (∀ i j, |(hSignSq T i j).im| ≤ A) → (‖∏ c ∈ U, co M T (none, c)‖ * ‖co M T‖ ^ m) ^ 4 * hDependsY T ^ (U.card + m) ≤ C
structure coefficientSpace (D : Datum2) {κ : Type} [Fintype κ] (t : Vec2 D.n ℝ → κ → ℂ) (Λ : Set (IntGL D.n)) (a j b : ℕ) (𝒥 : Vec2 D.n ℝ → ℂ) : Prop where
  holomorphic : 0 < a ∧ 0 < j ∧ D.IsHolomorphicAtIdentity 𝒥 ∧ ∀ i, D.IsHolomorphicAtIdentity (t · i)
  law : ∀ δ ∈ Λ, PureShimura2.IsAut2 D.L D.y₀ δ ∧ ∀ y ∈ D.X, ∃ s : ℂ, t (act2 δ y) = s • t y ∧ s ^ a * 𝒥 (act2 δ y) = D.idx5 (domainActionMatrix D δ) y ^ j * 𝒥 y
  low : ∃ C : ℝ, ∀ y ∈ D.X, 1 ≤ C * (‖t y‖ ^ (2 * a) * (‖𝒥 y‖ ^ 2 * blockMinGram D y ^ j))
  cusp_of_orders_11223 : ∀ y₁ ∈ D.X, ∃ k ≤ b, ∃ h : MvPolynomial κ ℂ, h.IsHomogeneous k ∧ eval (t y₁) h ≠ 0 ∧ ∀ m : ℕ, ∃ C : ℝ, ∀ y ∈ D.X,
    (‖eval (t y) h‖ * ‖t y‖ ^ m) ^ (2 * a) * (‖𝒥 y‖ ^ 2 * blockMinGram D y ^ j) ^ (k + m) ≤ C
section
variable {n g r : ℕ} {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (e : CoordinateRankEmbedding D μ₀ r B 𝔲)
structure BoundedCoefficients (q : ℕ) (s : MvPolynomial (Fin n × Fin (complexDimension2 D μ₀)) ℂ) : Prop where
  le : 0 < q ∧ q ≤ r + 1
  wt : ∀ (F : Matrix _ _ ℂ) (u : SquareMatrix (complexDimension2 D μ₀) ℂ), evalMatrix2 s (F * u) = u.det ^ q * evalMatrix2 s F
  ne : ∀ μ F, IsAdaptedFrame2 D μ₀ μ F → evalMatrix2 s (of F) ≠ 0
  law : ∀ μ F, IsAdaptedFrame2 D μ₀ μ F → ∀ (γ : IntGL n) (β : Siegel2.SubFamily (g + r)) (δ : IntGL B.D.n), MixedShimura2.FixesLowVectors β → PureShimura2.IsAut2 B.D.L B.D.y₀ δ →
    e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α → (∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * Siegel2.intToRat β.1 = Siegel2.intToRat β.1 * e.ρ x) →
    ∀ μ' ∈ hermitianDomain2 D μ₀, μ = γ.1.map Int.cast *ᵥ μ' → e.σ μ = modularAction β δ (e.σ μ') ∧
      evalMatrix2 s ((γ.1.map (Int.cast : ℤ → ℂ))ᵀ * of F) * (Siegel2.den β.1 (e.σ μ').1).det * B.D.idx5 (domainActionMatrix B.D δ) (e.σ μ').2 ^ q = evalMatrix2 s (of F)
  idx : ∀ μ F, IsAdaptedFrame2 D μ₀ μ F → ∀ t ∈ inducedMap D.L D.w ℂ 2, evalMatrix2 s ((1 + ad D.L ℂ t)ᵀ * of F) = evalMatrix2 s (of F)
  nm : ∀ μ F, IsAdaptedFrame2 D μ₀ μ F → ∀ a, IsAut2 D μ₀ a → ∀ μ' ∈ hermitianDomain2 D μ₀, μ = a.map ofReal *ᵥ μ' →
    ‖evalMatrix2 s ((a.map ofReal)ᵀ * of F)‖ ^ 2 * (hDependsY (e.σ μ').1 * blockMinGram B.D (e.σ μ').2 ^ q) =
      ‖evalMatrix2 s (of F)‖ ^ 2 * (hDependsY (e.σ μ).1 * blockMinGram B.D (e.σ μ).2 ^ q)
def Lw (M : ℕ) (Λ : Set (IntGL B.D.n)) (Γ : Subgroup (IntGL n)) : Prop := ∀ γ ∈ Γ, IsAut2 D μ₀ (γ.1.map Int.cast) ∧ ∃ β ∈ MixedShimura2.degree_closure_realization g r M, ∃ δ ∈ Λ,
  e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α ∧ ∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * Siegel2.intToRat β.1 = Siegel2.intToRat β.1 * e.ρ x
def boundedWeightRepresentation (b : ℕ) : Prop := n ≤ b ∧ r ≤ b ∧ (∀ i p p', PureShimuraBounds2.HeightAtMost2 b (e.ρ (Pi.single i 1) p p')) ∧ ∀ t ∈ inducedMap D.L D.w ℝ 2, ∀ A : ℝ,
  0 ≤ A → (∀ p p', |∑ i, t i * (e.ρ (Pi.single i 1) p p' : ℝ)| ≤ A) → ∀ i, |t i| ≤ b * A
def EntrywiseAnalyticAt (W : Set (B.P r)) (u : B.P r → ℂ) : Prop := ∀ (ι : Type) [Fintype ι] (Φ : (ι → ℂ) → B.P r) v,
  AnalyticAt ℂ (fun v => lexKey (Φ v)) v → (∀ᶠ v in 𝓝 v, Φ v ∈ W) → AnalyticAt ℂ (fun v => u (Φ v)) v
end
def IsHomogeneousOfDegree {A κ : Type} [Fintype κ] (X : Set A) (θ : A → κ → ℂ) (k : ℕ) (u : A → ℂ) : Prop :=
  (∀ x ∈ X, ∀ x' ∈ X, ∀ s : ℂ, θ x' = s • θ x → u x' = s ^ k * u x) ∧ ∃ C : ℝ, ∀ x ∈ X, ‖u x‖ ≤ C * ‖θ x‖ ^ k
def UniformlyHolds (Q : ∀ (n : ℕ) (D : ActionCompatibilityData n) (μ₀ : Vec2 n ℂ) (g r : ℕ) (B : MixedDatum g) (𝔲 : MixedShimura2.Sub r) (_ : CoordinateRankEmbedding D μ₀ r B 𝔲) (κ : Type) [Fintype κ],
    (B.P r → κ → ℂ) → Subgroup (IntGL n) → ℕ → Prop) : Prop :=
  forAllCoordinateEmbeddings fun n D μ₀ g r B 𝔲 e => ∀ M (κ : Type) [Fintype κ] (t : _ → κ → ℂ) Λ Γ a a' j b 𝒥, ScaleAtLeast65536 b → a ≤ b → a' ≤ b → j ≤ b → boundedWeightRepresentation e b →
    ModularFormData g r M a b → coefficientSpace B.D t Λ a' j b 𝒥 → Lw e M Λ Γ → Q n D μ₀ g r B 𝔲 e _ (stateAt (co M) t) Γ b
def GaloisEquivThetaRatios : Prop := forAllCoordinateEmbeddings fun _ _ _ _ _ _ _ e => ∃ q s, BoundedCoefficients e q s
def SiegelTestsExist : Prop := ∀ g M r R, ZilberPink3.logT 9 g M → ZilberPink3.layeredSizeAtMost g r M R → ∃ a ≤ E 1 R, ModularFormData g r M a (E 1 R)
def AnalyticCurveStatement : Prop := ForAllLatticeBases fun _ _ _ _ _ B _ _ g' τ M R => ∃ a ≤ E 1 (R + M), ∃ j ≤ E 1 (R + M), ∃ 𝒥,
  coefficientSpace B.D (fun y => Siegel2.thetaConstantAtLevel M (τ y)) {δ | ∃ δ' ∈ Siegel2.diagonal_equalizer_stable g' M, PureShimuraBounds2.B.IsEquivariantLift τ δ δ'} a j (E 1 (R + M)) 𝒥 ∧ ∀ y ∈ B.D.X, τ y ∈ Siegel2.siegelProof g'
def ScaledBoundStatement : Prop := forAllCoordinateEmbeddings fun _ _ _ _ _ _ _ e => ∀ R, separatedImageBound e R → boundedWeightRepresentation e (E 3 R)
def CutOutVanishingLoci : Prop := UniformlyHolds fun _ D μ₀ _ _ _ _ e κ _ Θ Γ b => ∀ δ (P : MvPolynomial κ ℂ), CoordDual Set.univ δ P →
  CutOutInWeight2 D.trivialValue2 μ₀ Γ (E 2 (δ + b)) {μ ∈ hermitianDomain2 D μ₀ | eval (Θ (e.σ μ)) P = 0}
def HomogeneousSeparation : Prop := UniformlyHolds fun _ D μ₀ _ _ _ _ e _ _ Θ Γ b =>
  (∀ μ ∈ hermitianDomain2 D μ₀, ∀ μ' ∈ hermitianDomain2 D μ₀, NonzeroScalarProportional (Θ (e.σ μ)) (Θ (e.σ μ')) → ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ) →
  ∀ δ, ∀ F ∈ formsLe2 D.trivialValue2 μ₀ Γ δ, ∀ μ₁ ∈ hermitianDomain2 D μ₀, F μ₁ ≠ 0 → ∃ k u, 0 < k ∧ k ≤ E 1 (δ + b) ∧ EntrywiseAnalyticAt (e.σ '' hermitianDomain2 D μ₀) u ∧
    IsHomogeneousOfDegree (e.σ '' hermitianDomain2 D μ₀) Θ k u ∧ u (e.σ μ₁) ≠ 0 ∧ ∀ μ ∈ hermitianDomain2 D μ₀, F μ = 0 → u (e.σ μ) = 0
def TorsionReductionRigidity : Prop := ∀ g r M (B : MixedDatum g) (κ : Type) [Fintype κ] (θ : _ → κ → ℂ) c growthParam baseData19 𝒯 (l : B.L r) x Δ k u, 0 < M → 3 ∣ M →
  MixedShimura2.Good g M c growthParam → B.D.Base M θ baseData19 → Siegel2.F.ImportedModel (B.X r) (stateAt (co M) θ) 𝒯 → TorsionMatrixCompatibility l x →
  Siegel2.F.Subvariety2 (B.X r) (Siegel2.F.coordForm (stateAt (co M) θ)) (levelOrbit M (pairedLocus l x)) → PureShimuraBounds2.B.StepFiber (pairedLocus l x) (stateAt (co M) θ) Δ → 0 < k → EntrywiseAnalyticAt (pairedLocus l x) u →
  IsHomogeneousOfDegree (pairedLocus l x) (stateAt (co M) θ) k u → ∀ p ∈ pairedLocus l x, u p ≠ 0 → ∃ P, CoordDual Set.univ (Δ * k) P ∧ eval (stateAt (co M) θ p) P ≠ 0 ∧
    ∀ z ∈ pairedLocus l x, u z = 0 → eval (stateAt (co M) θ z) P = 0
def BoundedAdmissibleExtensionExists : Prop := ForAllLatticeBases fun _ D μ₀ _ _ _ _ e _ τ _ R => ∃ 𝔥, MixedShimura2.IsAdmissibleExtension 𝔥 (signMatrix e τ μ₀) ∧ MixedShimura2.SizeAtMost2 𝔥 (E 2 R) ∧ MixedShimura2.lieLocus 𝔥 (signMatrix e τ μ₀) = signMatrix e τ '' hermitianDomain2 D μ₀
def FirstBranchReduction : Prop := SiegelTestsExist → AnalyticCurveStatement → ScaledBoundStatement → CutOutVanishingLoci → ∀ F, PureShimuraBounds2.MonotoneWithAckermannLowerBound F → ThetaUpperBounds F
def SecondBranchReduction : Prop := SiegelTestsExist → AnalyticCurveStatement → ScaledBoundStatement → HomogeneousSeparation → TorsionReductionRigidity → BoundedAdmissibleExtensionExists → ∀ F, PureShimuraBounds2.MonotoneWithAckermannLowerBound F → ThetaLowerBounds F
end ShimuraComponentBounds.IsProductDecomp
