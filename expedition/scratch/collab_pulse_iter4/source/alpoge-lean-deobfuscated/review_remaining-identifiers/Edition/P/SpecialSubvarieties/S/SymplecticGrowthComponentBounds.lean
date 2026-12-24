/- Reading edition
Defines growth compatibility of an equivariant map into a coordinate space together with
upper and lower degree transfer, and states how these combine with optimal bounds to give
component bounds for arithmetic quotients.
-/

import P.SpecialSubvarieties.Z.ZilberPinkStepImplications
import P.SpecialPoints.C.CoreStatementInterfaces

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds
open Matrix PureShimura2 MixedShimura3 MixedShimura3.MixedDatum
open PureShimuraBounds2 (ScaleAtLeast65536 A MonotoneWithAckermannLowerBound StrongGrowth hermitianDataHeightAtMost)
open GrowthBounds (IsCutOutByHomogeneousEquations)
open Siegel2 (NonzeroScalarProportional CoordinateFamily)
open Siegel2.F (coordForm)

section
variable {n : ℕ} (D : ActionCompatibilityData n) (μ₀ : Vec2 n ℂ) (Γ : Subgroup (IntGL n)) {P κ : Type} (X : Set P) (Θ : P → κ → ℂ) (SpecialSet2 : Set P → Prop) (σ : Vec2 n ℂ → P)
def hom_isSaturated (W : Set (Vec2 n ℂ)) : Set P := {p ∈ X | ∃ μ ∈ W, NonzeroScalarProportional (Θ (σ μ)) (Θ p)}
structure SymplecticGrowth : Prop where
  mem : Set.MapsTo σ (hermitianDomain2 D μ₀) X
  sep : ∀ μ ∈ hermitianDomain2 D μ₀, ∀ μ' ∈ hermitianDomain2 D μ₀, NonzeroScalarProportional (Θ (σ μ)) (Θ (σ μ')) ↔ ∃ γ ∈ Γ, μ' = γ.1.map Int.cast *ᵥ μ
  auxInput4 : (∀ S, MixedShimura3.IsSpecialSet D.trivialValue2 μ₀ Γ S → SpecialSet2 (hom_isSaturated X Θ σ S)) ∧
    ∀ Z ⊆ hom_isSaturated X Θ σ (hermitianDomain2 D μ₀), SpecialSet2 Z → ∃ S, MixedShimura3.IsSpecialSet D.trivialValue2 μ₀ Γ S ∧ Z = hom_isSaturated X Θ σ S
def Lower2 (c : ℕ → ℕ) : Prop := ∀ δ V, CutOutInWeight2 D.trivialValue2 μ₀ Γ δ V → IsCutOutByHomogeneousEquations X Θ Set.univ (c δ) (hom_isSaturated X Θ σ V)
def Upper (c : ℕ → ℕ) : Prop := ∀ δ Z, IsCutOutByHomogeneousEquations X Θ Set.univ δ Z → CutOutInWeight2 D.trivialValue2 μ₀ Γ (c δ) {μ ∈ hermitianDomain2 D μ₀ | σ μ ∈ Z}
def degreeZeroFaithful : Prop := ∀ x ∈ inducedMap D.L D.w ℚ 0, (∀ v ∈ inducedMap D.L D.w ℚ 1 ∪ inducedMap D.L D.w ℚ 2, ad D.L ℚ x *ᵥ v = 0) → x = 0
end
def ComponentBoundsFromGrowth : Prop := forAllPeriodPoints fun _ D μ₀ => ∀ Γ (P κ : Type) [Fintype κ] X (Θ : P → κ → ℂ) 𝒯 SpecialSet2 σ b (c c' : ℕ → ℕ), MixedShimura3.IsArithmeticSubgroup D μ₀ Γ →
  Siegel2.F.ImportedModel X Θ 𝒯 → Siegel2.F.hasSpecialClosure X (coordForm Θ) SpecialSet2 → SymplecticGrowth D μ₀ Γ X Θ SpecialSet2 σ → ScaleAtLeast65536 b → Fintype.card κ ≤ b → Monotone c → (∀ x, x ≤ c x) →
  Lower2 D μ₀ Γ X Θ σ c → Upper D μ₀ Γ X Θ σ c → optimalBoundsOfDegree X Θ SpecialSet2 c' → HasComponentBounds D.trivialValue2 μ₀ Γ fun δ => c (A 1 (c' (c δ) + b))
def GrowthDataFromUniform : Prop := ForAllRationalPeriodMaps fun _ D μ₀ _ r B _ e M _ _ Θ Γ => Siegel2.F.hasSpecialClosure (B.X r) (coordForm Θ) (SpecialSet2 M ⊥) ∧ SymplecticGrowth D μ₀ Γ (B.X r) Θ (SpecialSet2 M ⊥) e.σ ∧
  ∀ c, CutOutCorrespondence e Θ M Γ c → Lower2 D μ₀ Γ (B.X r) Θ e.σ c ∧ Upper D μ₀ Γ (B.X r) Θ e.σ c
def QualitativeGrowthReduction : Prop := ThetaBaseExistence → coordinateEmbeddingExists → compatibleLevelsExist → RationalPeriodMapEventually → ComponentBoundsFromGrowth → GrowthDataFromUniform → ComponentBoundsDescend → ComponentBoundsTransfer → UniformBoundsExist → ∀ S, optimalBoundsExist S → QualitativeComponentBoundsForm
def boundedOptimalBounds (F : ℕ → ℕ) (S : Scheme2) : Prop := ∀ g r M R (B : MixedDatum g), ZilberPink3.logT 9 g M → ZilberPink3.layeredSizeAtMost g r M R → IsBoundedContext B R →
  optimalBoundsOfDegree (B.X r) (stateAt (MixedShimura2.co M) ((S.C B.D).θ M)) (SpecialSet2 M ⊥) fun δ => F (δ + R)
def AutomorphicZilberPinkReduction : Prop := RationalPeriodMapAtLevel → ComponentBoundsFromGrowth → GrowthDataFromUniform → ComponentBoundsDescend → ComponentBoundsTransfer → ∀ F S, StrongGrowth F → (∀ R, ScaleAtLeast65536 R → F R ≤ ack 23 R) → PureShimuraBounds2.ExplicitInequalities2 F S →
  boundedFactorizationOnMinimalSpaces F → CompatibleLevelSubgroup F → EmbeddingUniformBounds F S → boundedOptimalBounds F S → AckermannComponentBoundsForm

section
variable {n g r g' : ℕ} {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (e : CoordinateRankEmbedding D μ₀ r B 𝔲) (τ : Vec2 B.D.n ℝ → CoordinateFamily g')
def signMatrix (μ : Vec2 n ℂ) : CoordinateFamily ((g + g') + (r + 0)) := MixedShimura2.reindexedBlockDiagonal (e.σ μ).1 (show CoordinateFamily (g' + 0) from τ (e.σ μ).2)
def IsCompatibleArithmeticGroup (M : ℕ) (Γ : Subgroup (IntGL n)) : Prop := MixedShimura3.IsArithmeticSubgroup D μ₀ Γ ∧ ∀ γ ∈ Γ, ∃ β ∈ MixedShimura2.degree_closure_realization g r M, ∃ δ, ∃ δ' ∈ Siegel2.diagonal_equalizer_stable g' M, PureShimuraBounds2.B.IsEquivariantLift τ δ δ' ∧
  e.α * γ.1.map Int.cast = δ.1.map Int.cast * e.α ∧ ∀ x, e.ρ (γ.1.map Int.cast *ᵥ x) * Siegel2.intToRat β.1 = Siegel2.intToRat β.1 * e.ρ x
end
variable (F : ℕ → ℕ)
def ForAllLatticeBases (Q : ∀ (n : ℕ) (D : ActionCompatibilityData n) (μ₀ : Vec2 n ℂ) (g r : ℕ) (B : MixedDatum g) (𝔲 : MixedShimura2.Sub r) (_ : CoordinateRankEmbedding D μ₀ r B 𝔲) (g' : ℕ),
    (Vec2 B.D.n ℝ → CoordinateFamily g') → ℕ → ℕ → Prop) : Prop :=
  forAllCoordinateEmbeddings fun n D μ₀ g r B 𝔲 e => ∀ g' m (c : HermitianTransfer.PeriodRepresentation B.D.L B.D.y₀ g' m) τ q M R, separatedImageBound e R → hermitianDataHeightAtMost c R → PureShimuraBounds2.B.HasCompatibleGaloisLift c τ → 0 < q → q ≤ R →
    PureShimuraBounds2.B.TraceSquareProportionalToKilling c q → ZilberPink3.logT 9 (g + g') M → Q n D μ₀ g r B 𝔲 e g' τ M R
def PeriodRepresentationOfChartBounds : Prop := forAllCoordinateEmbeddings fun _ D _ g _ B _ e => degreeZeroFaithful D → ∀ R, separatedImageBound e R → ∃ (m : ℕ) (c : HermitianTransfer.PeriodRepresentation B.D.L B.D.y₀ g m), hermitianDataHeightAtMost c (F R)
def ThetaSubgroupExists : Prop := ForAllLatticeBases fun _ D μ₀ g r _ _ e g' τ M R => (F R).factorial ∣ M → ∃ Γ, IsCompatibleArithmeticGroup e τ M Γ ∧ Index2 D μ₀ Γ (F (R + M)) ∧
  SymplecticGrowth D μ₀ Γ (MixedShimura2.siegelBlockMatrices (g + g') (r + 0)) (MixedShimura2.co M) (MixedShimura2.periodMatrix3.SpecialPointSystem M) (signMatrix e τ)
def ThetaUpperBounds : Prop := ForAllLatticeBases fun _ D μ₀ g r _ _ e g' τ M R => ∀ Γ, IsCompatibleArithmeticGroup e τ M Γ →
  Upper D μ₀ Γ (MixedShimura2.siegelBlockMatrices (g + g') (r + 0)) (MixedShimura2.co M) (signMatrix e τ) fun δ => F (δ + R + M)
def ThetaLowerBounds : Prop := ForAllLatticeBases fun _ D μ₀ g r _ _ e g' τ M R => ∀ Γ, IsCompatibleArithmeticGroup e τ M Γ → SymplecticGrowth D μ₀ Γ (MixedShimura2.siegelBlockMatrices (g + g') (r + 0)) (MixedShimura2.co M) (MixedShimura2.periodMatrix3.SpecialPointSystem M) (signMatrix e τ) →
  Lower2 D μ₀ Γ (MixedShimura2.siegelBlockMatrices (g + g') (r + 0)) (MixedShimura2.co M) (signMatrix e τ) fun δ => F (δ + R + M)
def ThetaFaithfulReduction : Prop := ComponentBoundsFromGrowth → ComponentBoundsDescend → ComponentBoundsTransfer → PureShimuraBounds2.B.BoundedPeriodRepresentationWithKillingTrace → MixedShimura2.periodMatrix3.TrivialUnipotentOptimal → ∀ F, MonotoneWithAckermannLowerBound F → (∀ R, ScaleAtLeast65536 R → F R ≤ ack 11 R) →
  boundedFactorizationOnMinimalSpaces F → PeriodRepresentationOfChartBounds F → ThetaSubgroupExists F → ThetaUpperBounds F → ThetaLowerBounds F → FaithfulActionComponentBoundsForm
end ShimuraComponentBounds
