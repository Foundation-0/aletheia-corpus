/- Reading edition
Defines quantitative statements about good primes, Galois images, torus elements, level
bounds and transport between data, then packages framework hypotheses implying single and
paired transcendence-degree tower bounds.
-/

import P.SpecialPoints.S.SegmentOutputPredicatesForPrimeReduction
import P.SpecialPoints.Q.QuantitativeDoubleCosetConditions
import P.SpecialPoints.A.AckermannBoundMonotonicity

set_option autoImplicit false
noncomputable section
namespace PureShimura2.EffectiveLieBound
open Matrix NumberField Module
open L (harm)
open Transfer4 (RulePiece queryKey Lower2 logT ForwardStep)
open E (ComplexSubfield IsMinimalFlat toPadicSquareMatrix IsConjugateAtLevel BoundedFrobeniusPrime)
open GeometricPointStabilizers hiding Place2 GeneralPosition2 IteratedContraction
open PadicLevelBounds (Val RationalPeriodMap Place2 Condition productCoeff RootDecomposition)
open SubdataAndModularForms (hMem8 hasBoundedRepresentationData)
open PureShimura2.Top (IsVariableOrZero boundedSubspaceWithPrime)
def strongSegmentCondition (mm : ℕ) {D : Datum2} (C : D.ThetaFamilyData) (y : Vec2 D.n ℝ) (U : RationalSubspace D.n) (t : Vec2 D.n ℤ) {p : ℕ} (v : RulePiece p) (E : ℕ) (x : Vec2 D.n ℝ) (w : ℕ → IntGL D.n)
    (𝔱 : RationalSubspace D.n) (δ₀ : SquareMatrix D.n ℚ) : Prop := 3 < p ∧ ∃ r₀ γ c e δ, C.GaloisCompatibleData v.σ y y γ ∧ SourceHypotheses.shareChannel C v r₀ y γ c E e x w 𝔱 δ₀ δ ∧
  PureShimuraBounds2.QuantitativeReduction.segmentLocalData mm p E (toFamily2 D U ⊔ hScaledBound D U t) t y x γ w 𝔱
def boundedTorusElementStatement (mm : ℕ) : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ 𝔱 x B a f d, D.IsAdmissibleExtension 𝔱 x → SemisimpleElementData D 𝔱 B a f d → 0 < mm → ∃ d', 0 < d' ∧ d' ≤ (B + 2) ^ c ∧
  ∀ (l : ℕ) [Fact l.Prime] (N : ℕ), ¬ l ∣ d' → 0 < N → N.Coprime l → ∃ (s : SquareMatrix D.n ℚ) (q : ℕ) (A : SquareMatrix D.n ℤ), D.Hom D s ∧
    (∀ b ∈ 𝔱, s *ᵥ b = b) ∧ q.Coprime (l * N) ∧ Lower2 q s ∧ (q : ℚ) • (s - 1) = (N : ℚ) • queryKey A ∧
      s ∈ Algebra.adjoin ℚ {ad D.L ℚ (matrixCentralizer a)} ∧ UniformPowerComparison 0 ⊤ (hsCompat l 𝔱) (toPadicSquareMatrix (s ^ mm))
variable (S : Scheme2)
namespace PrimePowerGaloisDescent.N
def HasPrimeLocalData {D : Datum2} (C : D.ThetaFamilyData) (y : Vec2 D.n ℝ) (U : RationalSubspace D.n) (t : Vec2 D.n ℤ) {p : ℕ} (v : RulePiece p) (E : ℕ) (x : Vec2 D.n ℝ) (w : ℕ → IntGL D.n)
    (𝔱 : RationalSubspace D.n) (δ₀ : SquareMatrix D.n ℚ) : Prop := 3 < p ∧ ∃ r₀ γ c e δ, C.GaloisCompatibleData v.σ y y γ ∧ SourceHypotheses.shareChannel C v r₀ y γ c E e x w 𝔱 δ₀ δ ∧
  PureShimuraBounds2.EffectiveBounds3.subspaceAndVectorPreservation p (toFamily2 D U ⊔ hScaledBound D U t) t y x w 𝔱
def SchemeClass {D : Datum2} {C : D.ThetaFamilyData} {k y} (R : CompatibleLAdicSystem C k y) (U : RationalSubspace D.n) (t : Vec2 D.n ℤ) (e : SquareMatrix D.n ℂ) (K : ComplexSubfield) (N : ℕ) (s : hgLe2 k) : Prop :=
  0 < N ∧ ∀ p (v : RulePiece p) (σ : hgLe2 k) E x w 𝔱 δ₀, v.σ = σ → ¬ p ∣ N → R.natSmulCancels N σ s → HasPrimeLocalData C y U t v E x w 𝔱 δ₀ → GaloisCompatibility D.L e (intervalProjection2 e 𝔱) K
def ZetaTheory : Prop := ForAllMinimalIdeals S fun _ D _ k _ R U t _ => ∀ e (K : ComplexSubfield) (G₀ : Subgroup (hgLe2 k)), IsEquivariantEmbedding D U e → FiniteDimensional ℚ K → G₀.index ≠ 0 →
  ∃ N, ∃ s ∈ G₀, SchemeClass R U t e K N s
def ZetaZerosReduction : Prop := BoundedFrobeniusPrime → LAdicLieSpanContains S → TorusDecompositionFacts → ZetaTheory S
end PrimePowerGaloisDescent.N
def boundedPrimeReductionStatement (mm : ℕ) : Prop := ∀ D U₀, boundedSubspaceWithPrime D U₀ → hasBoundedRepresentationData D → ∃ c N₀ : ℕ, 0 < N₀ ∧ ∀ y ∈ project2 U₀, ∀ k η U t (B : ℕ), (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η →
  FrameworkConditions D y U t B → let X : ℝ := finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : ComplexSubfield), 0 < r ∧ Real.log r ≤ X ^ c ∧ FiniteDimensional ℚ k₁ ∧ finrank ℚ ↥(k ⊔ k₁) ≤ c * finrank ℚ k ∧ IsFixedByInertia r (hgLe2 k₁) ∧
    ∀ k' (R : CompatibleLAdicSystem (S.C D) k' y) p (v : RulePiece p) (σ : hgLe2 k') d, k₁ ≤ k' → PadicFrobeniusLift.tailComplementSum v → v.σ = σ → ¬ p ∣ r → R.natSmulCancels N₀ σ 1 → R.AdmissibleFrame σ p d →
      ∃ E x w 𝔱 δ₀, strongSegmentCondition mm (S.C D) y U t v E x w 𝔱 δ₀ ∧ (E : ℝ) ≤ (X + p) ^ c
def galoisImageComparisonStatement (mm : ℕ) : Prop := ForAllMinimalIdeals S fun c D C k y R U t B => ∀ p (v : RulePiece p) (σ : hgLe2 k) E x w 𝔱 δ₀, v.σ = σ → strongSegmentCondition mm C y U t v E x w 𝔱 δ₀ →
  ∃ (d : ℕ) (𝓑 : Finset ℕ), 0 < d ∧ d ≤ (B + E + 2) ^ c ∧ 2 ^ 𝓑.card ≤ E ∧ ∀ (l : ℕ) [Fact l.Prime] W, ¬ l ∣ d * p → l ∉ 𝓑 →
    HasBoundedProjectiveCoords p w W → UniformPowerComparison c (hsCompat l (toFamily2 D U)) ((hsCompat l 𝔱).map W.mulVecLin) (R.ϱ l σ)
def embeddingLevelBoundStatement (mm : ℕ) : Prop := ∀ f : ℕ, ForAllMinimalIdeals S fun c D C k y R U t B => ∀ e (K : ComplexSubfield) [NumberField K] p (v : RulePiece p) (σ : hgLe2 k) (E : ℕ) x w 𝔱 δ₀, IsEquivariantEmbedding D U e →
  finrank ℚ K ≤ f → v.σ = σ → strongSegmentCondition mm C y U t v E x w 𝔱 δ₀ → GaloisCompatibility D.L e (intervalProjection2 e 𝔱) K →
  ∃ N, PrimePowerGaloisDescent.N.SchemeClass R U t e K N σ ∧ (N : ℝ) ≤ (B + Real.log (p + E) + Real.log |(discr K : ℝ)| + 2) ^ c
def transportForwardStepStatement (mm : ℕ) : Prop := ∀ D' : Datum2, ForAllMinimalIdeals S fun c D C k y R U t _ => ∀ y' (R' : CompatibleLAdicSystem (S.C D') k y') U' β e e' ψ (K : ComplexSubfield) p (v : RulePiece p) (σ : hgLe2 k)
  (E d m : ℕ) x w 𝔱 δ₀, IsMinimalFlat D' U' y' → ExplicitAbc ψ U U' β e e' → v.σ = σ → strongSegmentCondition mm C y U t v E x w 𝔱 δ₀ → GaloisCompatibility D.L e (intervalProjection2 e 𝔱) K → R'.AdmissibleFrame σ p d →
  0 < m → (∀ (l : ℕ) [Fact l.Prime] (j : ℕ), ∀ a ∈ U, R'.ϱ l σ ^ (m * j) *ᵥ indexMap2 (β *ᵥ a) = toPadicMatrix β *ᵥ R.ϱ l σ ^ (m * j) *ᵥ indexMap2 a) →
  ∀ M, logT p M → ∃ x' tPrime δ, minpoly ℚ δ = minpoly ℚ δ₀ ∧ DiagonalTorsion D y U t ((E + d) ^ c) x' tPrime δ ∧ respectsWeights ψ p ((E + d) ^ c) δ ∧ IsAnalyticallyIrreducible D K e tPrime ∧
    ForwardStep C v ((E + d) ^ c) M x' y ∧ ForwardStep C v ((E + d) ^ c) M y x'
theorem strongSegmentCondition.to_combined_input {mm D C y U t p v E x w 𝔱 δ₀} (h : @strongSegmentCondition mm D C y U t p v E x w 𝔱 δ₀) : PrimePowerGaloisDescent.N.HasPrimeLocalData C y U t v E x w 𝔱 δ₀ :=
  let ⟨hStep16, r₀, γ, c, e, δ, a, k, s⟩ := h; ⟨hStep16, r₀, γ, c, e, δ, a, k, s.2⟩
end PureShimura2.EffectiveLieBound
namespace PureShimuraBounds2.Setup6
open PureShimura2 EffectiveLieBound
open PureShimura2.Top (boundedSubspaceWithPrime)
open SubdataAndModularForms (hasBoundedRepresentationData)
variable (S : Scheme2) (D D' : Datum2) (U₀ : RationalSubspace D.n) (m f R : ℕ)
def primeReductionWitness := witnessRelation fun h : boundedPrimeReductionStatement S m ∧ boundedSubspaceWithPrime D U₀ ∧ hasBoundedRepresentationData D => h.1 D U₀ h.2.1 h.2.2
def torusElementWitness := rowSchedule fun h : boundedTorusElementStatement m => h D
def galoisComparisonWitness := rowSchedule fun h : galoisImageComparisonStatement S m => h D
def levelBoundWitness := rowSchedule fun h : embeddingLevelBoundStatement S m => h f D
def transportStepWitness := rowSchedule fun h : transportForwardStepStatement S m => h D' D
structure ParameterBoundsSetup : Prop where
  selectionMatrix : boundedSubspaceWithPrime D U₀
  sz : SizeAtMost2 D R
  hFinMod : (S.C D).r 3 ≤ R ∧ flagWeightsSatisfy R ((S.C D).ζ 3)
  x_of_ground_relation_and_m : ∃ c ≤ R, ∃ n ≤ R, conductorInertiaConst S D c n
  hIgnore : ∃ r₀ ≤ R, ∃ _ : Fact r₀.Prime, 2 < r₀ ∧ (∀ y ∈ D.X, y ∈ project2 U₀ → SourceHypotheses.Condition D r₀ y) ∧ QuantitativeReduction.BoundedReductionWitnesses S D R r₀
def SingleTowerConstantBound : Prop := ∀ D U₀ R, absoluteConstsBounded R → ParameterBoundsSetup S D U₀ R → ∃ c ≤ A 300 R, KillingProjectionExponent S D U₀ c
def PairedTowerConstantBound : Prop := ∀ D D' U₀ shiftedIndexPrime f R, absoluteConstsBounded R → ParameterBoundsSetup S D U₀ R → boundedRepresentationExtras D R → ParameterBoundsSetup S D' shiftedIndexPrime R → f ≤ R → ∃ c ≤ A 300 R, pairedTowerConst S D D' U₀ shiftedIndexPrime f c
def frameworkImpliesTowerBounds : Prop := F.CanonicalHeights2 → F.SpecialLieStructure → F.MinimalLieDomainProperties → F.LieDomainTransportByIsomorphism → PureShimura2.AdaptedPolynomialBasis → PureShimura2.QuadraticProjectionBound → LinearGroup.BlockStatementFamily → PadicFrobeniusLift.CoordinateDenominatorBound → Siegel2.uniformHeightOrSubspace.EffectiveConductorInertiaBound → EffectiveBounds3.BoundedStabilizerConstant →
  ∀ S, GeometricPointStabilizers.Ext S → GeometricPointStabilizers.LAdicLieSpanContains S → GeometricPointStabilizers.TorusDecompositionFacts → SingleTowerConstantBound S ∧ PairedTowerConstantBound S
end PureShimuraBounds2.Setup6
