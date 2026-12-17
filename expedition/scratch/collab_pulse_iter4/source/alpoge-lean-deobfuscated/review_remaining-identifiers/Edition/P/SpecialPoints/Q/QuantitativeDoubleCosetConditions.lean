/- Reading edition
Defines uniform bounds for finite reduction families, integral vectors, charts and theta
systems, together with counting and invariance conditions for rational matrix sets.
-/

import P.SpecialPoints.G.GaloisTraceDescentConstants
import P.SpecialPoints.F.FieldResultBoundStatements
import P.SpecialPoints.E.EffectiveLieDataAndRepresentationBounds
import P.PureShimura.S.SimpleStabilizerAndPullback
import P.PureShimura.I.InverseDerivativeNormBounds
import P.PureShimura.M.MaximalSpectrumElementBounds
import P.PureShimura.M.ModelValuationInterfaceStatements

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2.EffectiveBounds3
open PureShimura2 Setup6 Matrix
open Transfer4 (RulePiece queryKey Lower2)
def extractTriplePredicate {X : Prop} {α β : Type} {γ : β → Type} {P : α → ∀ b, γ b → Prop} (_ : X → ∃ a b c, P a b c) := P
variable (S : Scheme2) (D : Datum2) (n b : ℕ)

def BoundedStabilizerConstant : Prop := ∀ n R, ScaleAtLeast65536 R → n ≤ R → ∃ c ≤ A 9 R, stabilizerConst n c
def factorialSpanModulusBound : Prop := ∀ n, rowSchedule (fun h : GeometricPointStabilizers.ModularNonmembershipWitness => h n) (n.factorial * (n + 1) ^ (n + 1)).factorial
def adjointPolynomialDegreeBound : Prop := ∀ D : Datum2, rowSchedule (fun h => GeometricPointStabilizers.SpectrumMaximizingElements.exists_generic_spectrum_polynomial h D) (2 * D.n ^ 2)
def congruencePreservesPrimeBlock : Prop := ∀ (D : Datum2) (r₀ : ℕ) [Fact r₀.Prime], ∀ γ ∈ D.level2 3, ∀ y, SourceHypotheses.Condition D r₀ y → SourceHypotheses.Condition D r₀ (act2 γ y)
def boundedIntegralVector : Prop := ∃ t : Vec2 D.n ℤ, (∀ i, |t i| ≤ b) ∧ rowSchedule (fun h : LinearGroup.DominatingRationalVectorExists => h D) t
def boundedReductionFamily : Prop := ∃ (c : ℝ) (PP : Finset (IntGL D.n)), witnessRelation (fun h : PureShimura2.AdaptedPolynomialBasis => h D) c PP ∧ PP.card ≤ b ∧ ∀ P ∈ PP,
  rowSchedule (fun h : PureShimura2.QuadraticProjectionBound ∧ 0 < c => h.1 D P c h.2) b ∧ ∀ P' ∈ PP, rowSchedule (fun h : LinearGroup.IntertwinerEntryBound ∧ 0 < c => h.1 D P P' c h.2) b
def matrixEntryBoundAtPoint : Prop := ∀ U y N v, D.TorsionMatrixCompatibility U y → D.IsCellProjection U N v → ∀ i j, |(v i j : ℝ)| ≤ N * ValuationMatrixBounds.bracket2 b y
def boundedChartWitnesses (c : FunctionalTranscendence.ThetaCoordinateChange D) : Prop := ∃ Φ T, witnessRelation (fun h : witnessRelation (fun _ : True => GeometricPointStabilizers.bigN.exists_theta_chart c) Φ T => h) (b : ℝ)⁻¹ b
variable (F : ℕ → ℕ)
def uniformIntegralVectorBound := ValuationMatrixBounds.forAllPeriodPoints F fun D _ b => boundedIntegralVector D b
def uniformReductionFamilyBound := ValuationMatrixBounds.forAllPeriodPoints F fun D _ => boundedReductionFamily D
def uniformMatrixEntryBound := ValuationMatrixBounds.forAllPeriodPoints F fun D _ => matrixEntryBoundAtPoint D
def uniformChartWitnessBound := ValuationMatrixBounds.forAllPeriodPoints F fun D R b => ∀ c : FunctionalTranscendence.ThetaCoordinateChange D, ValuationMatrixBounds.LocalAlgebraicChart D R c → boundedChartWitnesses D b c
def boundedFactorizationOnMinimalSpaces : Prop := ∀ D R, isBoundedDatum D R → ∃ (ι : Type) (_ : Fintype ι) (E : ι → Datum2) (α : ∀ j, GeometricPointStabilizers.SymplecticGrowth D (E j)) (β : ∀ j, GeometricPointStabilizers.SymplecticGrowth (E j) D),
  Fintype.card ι ≤ F R ∧ (∀ j, D.Hom (E j) (α j) ∧ LatticeExpressionJoinBound.hasBoundedRepresentationData (F R) (E j) ∧ ReducedFourVertexData (F R) (α j) ∧ ReducedFourVertexData (F R) (β j) ∧ ∃ U₀, LatticeExpressionJoinBound.boundedSubspaceWithPrime (F R) (E j) U₀ ∧
    ∀ a, α j *ᵥ a ∈ U₀) ∧ ∀ U y, PureShimura2.E.IsMinimalFlat D U y → Minimal (fun V => D.IsMinimalLie V y ∧ V ≠ ⊥) U → ∀ a ∈ U, ∑ j, β j *ᵥ α j *ᵥ a = a

def boundedFieldPointExistence := ValuationMatrixBounds.forAllPeriodPoints F fun D _ b => ∃ y k, (S.C D).Support2 k y ∧ (S.C D).HasIntegralHeightBound k y b ∧ Module.finrank ℚ k ≤ b
def UniformSeparatingFormsBound := ValuationMatrixBounds.forAllPeriodPoints F fun D _ b => ∃ c ≤ b, rowSchedule (fun h : GeometricPointStabilizers.SeparatingFormsExist2 S => h D) c
def scaledThetaComparison {r : ℕ} (z : Vec2 D.n ℝ → Fin r → ℂ) : Prop := ∀ w Δ, W.CoordinateRankEmbedding D 3 w z Δ → W.scaledOrbitSet D 3 w ((S.C D).θ 3) z →
  ∃ (ρ : ℂ) (d : ℕ), ∃ k ≤ b, ρ ≠ 0 ∧ 0 < d ∧ 0 < k ∧ W.ExplicitAbc D.X b d k w (fun x => ρ • z x) ((S.C D).θ 3)
def boundedThetaComparisonSystem : Prop := ∃ c ≤ b, ∃ r z, extractTriplePredicate (fun h : SubdataAndModularForms.ModelProjectiveEmbeddingBounds S ∧ SubdataAndModularForms.hasBoundedRepresentationData D => h.1 D h.2 n) c r z ∧ scaledThetaComparison S D b (z D 3)
def boundedAlternateThetaSystem : Prop := ∃ c ≤ b, ∃ r z, extractTriplePredicate (fun h : ModelValuationsAndHeights.ModelProjectiveEmbeddingBounds S ∧ SubdataAndModularForms.hasBoundedRepresentationData D => h.1 D h.2 n) c r z ∧ scaledThetaComparison S D b (z D 3)

variable {D}
def UniformQuantitativeBounds (c p E : ℕ) (t : Vec2 D.n ℤ) (γ : ℕ → SquareMatrix D.n ℤ) (w : ℕ → IntGL D.n) (𝔱 : RationalSubspace D.n) : Prop := c < p ∧
  ∀ (N : ℕ) (g : SquareMatrix D.n ℚ), Transfer4.logT p N → c.factorial ∣ N → D.Hom D g → g *ᵥ matrixCentralizer t = matrixCentralizer t → Lower2 N g → (∃ A, queryKey (γ (N ^ 2)) * g = g * queryKey A) →
    Set.encard {Λ : Set (SquareMatrix D.n ℚ) | ∃ (s : SquareMatrix D.n ℚ) (d : ℕ), D.Hom D s ∧ (∀ a ∈ 𝔱, s *ᵥ a = a) ∧ d.Coprime N ∧ Lower2 d s ∧
      Λ = {B | ∃ (d' : ℕ) (A : SquareMatrix D.n ℤ), d'.Coprime N ∧ (d' : ℚ) • B = s * queryKey (w (N ^ 2))⁻¹.1 * g * queryKey A}} ≤ E
def subspaceAndVectorPreservation (p : ℕ) (U : RationalSubspace D.n) (t : Vec2 D.n ℤ) (y x : Vec2 D.n ℝ) (w : ℕ → IntGL D.n) (𝔱 : RationalSubspace D.n) : Prop :=
  x ∈ D.subspaceSlice U y ∧ 𝔱 ≤ U ∧ (∀ M, Transfer4.logT p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, queryKey (w M).1 *ᵥ a ∈ U) ∧ True
def Sub (c p E : ℕ) (U : RationalSubspace D.n) (t : Vec2 D.n ℤ) (y x : Vec2 D.n ℝ) (γ : ℕ → SquareMatrix D.n ℤ) (w : ℕ → IntGL D.n) (𝔱 : RationalSubspace D.n) : Prop :=
  UniformQuantitativeBounds c p E t γ w 𝔱 ∧ subspaceAndVectorPreservation p U t y x w 𝔱
end PureShimuraBounds2.EffectiveBounds3
