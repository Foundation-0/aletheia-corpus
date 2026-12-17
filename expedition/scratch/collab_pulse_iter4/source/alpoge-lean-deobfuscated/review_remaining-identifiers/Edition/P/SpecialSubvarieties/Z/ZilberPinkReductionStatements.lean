/- Reading edition
Defines the propositions used to reduce the main finiteness result to smaller steps,
covering height bounds on lift fibers, auxiliary vanishing polynomials, optimal subvariety
counts, descent trees, and uniform component bounds for period embeddings.
-/

import P.SpecialSubvarieties.S.ShimuraComponentBoundDefinitions
import P.Shimura.J.JacobianControlAndWeaklySpecialSets
import P.SpecialPoints.A.AutomorphicReductionInputs
import P.SpecialPoints.A.AuxiliaryPolynomialReductionStatements
import P.AdditionalResults.E.EffectiveOptimalSubvarietyInputs

set_option autoImplicit false
noncomputable section
namespace ShimuraComponentBounds
open Matrix PureShimura2 MixedShimura3 MixedShimura3.MixedDatum MvPolynomial
open PureShimuraBounds2 (ScaleAtLeast65536 A MonotoneWithAckermannLowerBound StrongGrowth hxPolar integerLogHeight flagWeightsSatisfy hasBoundedCoords coeffBound2 isBoundedDatum ReducedFourVertexData SourceSlot LevelFunction)
open ZilberPink3 (RelationInput RankPresentation StepFiber CoordinateRelationDegreeBound PolynomialKernelTestBound OptimalSubvarietyBounds2)
open GrowthBounds (IsCutOutByHomogeneousEquations CoordDual)
open Siegel2 (NonzeroScalarProportional)
open Siegel2.F (coordForm IsOptimalAt GaloisRelated)
open MixedShimura2.Special2 (ComplexSubfield coordinateRatio ht logRootDiscriminant2 LaurentPoly isInertConjugate)

section
variable (S : SpecialPointSystem)
def natSmulCancels (b : ℕ) : Prop := Fintype.card S.κ ≤ b ∧ flagWeightsSatisfy b S.ζ ∧ (∀ T ∈ S.𝒯, T.card ≤ b) ∧ coeffBound2 b fun x : S.κ → ℂ => ∃ p ∈ S.X, NonzeroScalarProportional (S.θ p) x
def polyMap {S S' : SpecialPointSystem} (R : S.IsTranslationBound S') (b : ℕ) : Prop :=
  coeffBound2 b fun z : (S.κ → ℂ) × (S'.κ → ℂ) => ∃ p p', R.R p p' ∧ NonzeroScalarProportional (S.θ p) z.1 ∧ NonzeroScalarProportional (S'.θ p') z.2
def ForAllThetaCoordinateModels (R : ℕ) (Q : ∀ μ, (Fin μ → ℂ) → ℕ → ℝ → S.A → Prop) : Prop := ∀ μ ≤ R, ∀ 𝒢 : Set (MvPolynomial (Fin μ ⊕ S.κ) ℤ), RankPresentation R 𝒢 →
  ∀ a d (H t : ℝ), ∀ p ∈ StepFiber S.X S.θ 𝒢 a, RelationInput a d H → RelationInput (Sum.elim a (coordinateRatio (S.θ p))) d t → ¬ IsOptimalAt S.X S.θ S.sp (StepFiber S.X S.θ 𝒢 a) p → Q μ a d H p
def fiberHeightBound (R c : ℕ) : Prop := ForAllThetaCoordinateModels S R fun _ a d H p => RelationInput (Sum.elim a (coordinateRatio (S.θ p))) d ((d + H + 2) ^ c)
def sourceThreeBounds (R c : ℕ) : Prop := ForAllThetaCoordinateModels S R fun _ a d H p => RelationInput (Sum.elim a (coordinateRatio (S.θ p))) d ((d + H + 2) ^ c) ∨
  ∃ (σ : ℂ ≃+* ℂ) (p' : S.A), (∀ i, σ (a i) = a i) ∧ GaloisRelated S.X S.θ σ p p' ∧ S.Id c p'
def levelFromHeightBound (c : ℕ) : Prop := ∀ p ∈ S.X, ∀ d (t : ℝ), RelationInput (coordinateRatio (S.θ p)) d t → ∃ N : ℕ, (N : ℝ) ≤ (d + t + 2) ^ c ∧ S.KernelTestBounds (S.sp p) N
def AdaptedValuationEstimates (R c : ℕ) : Prop := ∀ e V, 0 < e → e ≤ R → IsCutOutByHomogeneousEquations S.X S.θ Set.univ R V → ∀ (k N : ℕ) (T : Finset S.A), 1 ≤ N →
  (∀ p ∈ T, p ∈ V ∧ S.sd p = k ∧ ∃ N' ≤ N, S.KernelTestBounds (S.sp p) N') → (∀ p ∈ T, ∀ q ∈ T, NonzeroScalarProportional (S.θ p) (S.θ q) → p = q) →
  c * (N : ℝ) ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, IsOptimalAt S.X S.θ S.sp V p
def BoundedDegreeAlgebraicRelations (c : ℕ) : Prop := S.KernelTestBounds S.X c ∧ ∀ N, {Z | S.SpecialSet2 Z ∧ S.KernelTestBounds Z N}.ncard ≤ (N + 2) ^ c ∧
  ∀ Z, S.SpecialSet2 Z → S.KernelTestBounds Z N → CoordinateRelationDegreeBound S.θ (S.complexDimension2 Z) ((N + 2) ^ c) Z
def descentTreeExists (F : ℕ → ℕ) (R : ℕ) : Prop := ∃ (J : Type) (S' : J → SpecialPointSystem) (UniformPowerComparison : ∀ j, S.IsTranslationBound (S' j)) (G : ∀ j, S.A → (S' j).A → Prop) (n z : J → ℕ),
  (∀ p ∈ S.X, ∃ j p', z j ≤ R ∧ G j p p') ∧ ∀ j, n j ≤ R ∧ natSmulCancels (S' j) (z j) ∧ polyMap (UniformPowerComparison j) (z j) ∧ (∀ R' ≥ z j, sourceThreeBounds (S' j) R' (F R')) ∧
    (∀ p p', G j p p' → (UniformPowerComparison j).R p p' ∧ (S' j).sd p' + (UniformPowerComparison j).lam ≤ S.sd p) ∧
    (∀ σ : ℂ ≃+* ℂ, (∀ x, flagWeightsSatisfy (z j) x → σ x = x) → ∀ p p' p₁ p₁', G j p p' → GaloisRelated S.X S.θ σ p p₁ → GaloisRelated (S' j).X (S' j).θ σ p' p₁' → G j p₁ p₁') ∧
    ∀ c ≥ z j, ∀ p p', G j p p' → (S' j).Id c p' → ∃ j' p'', n j < n j' ∧ z j' ≤ F c ∧ G j' p p''
end
def MixedArithmeticStatement : Prop := ∀ F S R, MonotoneWithAckermannLowerBound F → ScaleAtLeast65536 R → natSmulCancels S R → descentTreeExists S F R → fiberHeightBound S R (integerLogHeight (hxPolar F) R)
def FinitenessFromHeightBounds : Prop := ∀ F S R c, MonotoneWithAckermannLowerBound F → ScaleAtLeast65536 R → R ≤ c → natSmulCancels S R → fiberHeightBound S R c → levelFromHeightBound S c → (∀ R' ≥ R, AdaptedValuationEstimates S R' (F R')) →
  PolynomialKernelTestBound S.X S.θ S.sp S.KernelTestBounds R (hxPolar F c)

section
variable {P κ : Type} [Fintype κ] (X : Set P) (θ : P → κ → ℂ) (SpecialSet2 : Set P → Prop)
def OptimalCountBound2 (ω : ℕ) (V : Set P) : Prop := {W | Siegel2.F.Optimal2 X (coordForm θ) SpecialSet2 V W}.Finite ∧ {W | Siegel2.F.Optimal2 X (coordForm θ) SpecialSet2 V W}.ncard ≤ ω ∧
  ∀ W, Siegel2.F.Optimal2 X (coordForm θ) SpecialSet2 V W → CoordinateRelationDegreeBound θ (Siegel2.F.dim X (coordForm θ) W) ω W
def auxiliaryPolynomialExists2 (f : ℕ → ℕ) : Prop := ∀ d V, Siegel2.F.Subvariety2 X (coordForm θ) V → CoordinateRelationDegreeBound θ (Siegel2.F.dim X (coordForm θ) V) d V → ∃ Θ : MvPolynomial κ ℂ,
  CoordDual Set.univ (f d) Θ ∧ (∃ p ∈ V, eval (θ p) Θ ≠ 0) ∧ ∀ W, Siegel2.F.Subvariety2 X (coordForm θ) W → W ⊆ V →
    Siegel2.F.sectionMassDefect X (coordForm θ) SpecialSet2 W < Siegel2.F.sectionMassDefect X (coordForm θ) SpecialSet2 V → ∀ p ∈ W, eval (θ p) Θ = 0
def optimalBoundsOfDegree (c : ℕ → ℕ) : Prop := ∀ δ V, IsCutOutByHomogeneousEquations X θ Set.univ δ V → OptimalCountBound2 X θ SpecialSet2 (c δ) V
structure PowerOfTwoConstraints (uniformAuxiliaryCoordinateData : Set P → Prop) (j s : ℕ) (isSpecial : Set (Fin j → P) → Prop) (neighborhood : (Fin j → P) → Set (Fin j → P)) : Prop where
  sub : ∀ Z, isSpecial Z → Siegel2.F.Subvariety2 (Set.univ.pi fun _ => X) (coordForm fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) Z
  left_independent_input_proof : {Z | isSpecial Z}.Countable ∧ ∀ p ∈ Set.univ.pi fun _ => X, IsLeast {Z | isSpecial Z ∧ p ∈ Z} (neighborhood p)
  up : ∀ Y (Z : Fin j → Set P) (p : Fin j → P), uniformAuxiliaryCoordinateData Y → (∀ i, SpecialSet2 (Z i) ∧ p i ∈ Y ∩ Z i) → ∀ T, IsLeast {T | SpecialSet2 T ∧ Y ⊆ T} T →
    (∀ i, Z i ⊆ T) → ∃ p' : Fin j → P, (∀ i, p' i ∈ X ∧ NonzeroScalarProportional (θ (p i)) (θ (p' i))) ∧ (Siegel2.F.dim (Set.univ.pi fun _ => X)
      (coordForm fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) (neighborhood p') : ℤ) ≤ s + ∑ i, ((Siegel2.F.dim X (coordForm θ) (Z i) : ℤ) +
        Siegel2.F.dim X (coordForm θ) Y - Siegel2.F.dim X (coordForm θ) T)
  low : ∀ V Y (p : Fin j → P), Siegel2.F.Subvariety2 X (coordForm θ) V → IsLeast {Y | uniformAuxiliaryCoordinateData Y ∧ V ⊆ Y} Y → (∀ i, p i ∈ V) →
    (Set.univ.pi fun _ => V) ⊆ neighborhood p → j * Siegel2.F.dim X (coordForm θ) Y ≤ Siegel2.F.dim (Set.univ.pi fun _ => X)
      (coordForm fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) (neighborhood p)
end
def IterationCountBound : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 SpecialSet2 b f, Siegel2.F.ImportedModel X θ 𝒯 → Siegel2.F.hasSpecialClosure X (coordForm θ) SpecialSet2 → ScaleAtLeast65536 b →
  Fintype.card κ ≤ b → CoordinateRelationDegreeBound θ (Siegel2.F.dim X (coordForm θ) X) b X → Monotone f → (∀ x, A 1 x ≤ f x) → auxiliaryPolynomialExists2 X θ SpecialSet2 f →
    optimalBoundsOfDegree X θ SpecialSet2 fun δ => f^[3 * b + 9] (δ + b)
def KeyVanishingStatement : Prop := ∀ (P κ : Type) [Fintype κ] X (θ : P → κ → ℂ) 𝒯 SpecialSet2 uniformAuxiliaryCoordinateData b (c : ℕ → ℕ), Siegel2.F.ImportedModel X θ 𝒯 → Siegel2.F.hasSpecialClosure X (coordForm θ) SpecialSet2 →
  Siegel2.F.hasSpecialClosure X (coordForm θ) uniformAuxiliaryCoordinateData → (∀ Z, SpecialSet2 Z → uniformAuxiliaryCoordinateData Z) → ScaleAtLeast65536 b → Fintype.card κ ≤ b → Monotone c → (∀ R j, j ≤ R → ∃ isSpecial neighborhood, PowerOfTwoConstraints X θ SpecialSet2 uniformAuxiliaryCoordinateData j b isSpecial neighborhood ∧
    ∀ 𝒢 : Set (MvPolynomial (Fin 0 ⊕ (Fin j → κ)) ℤ), RankPresentation R 𝒢 → OptimalCountBound2 (Set.univ.pi fun _ => X) (fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) isSpecial (c R)
      (StepFiber (Set.univ.pi fun _ => X) (fun p (c : Fin j → κ) => ∏ i, θ (p i) (c i)) 𝒢 0)) → auxiliaryPolynomialExists2 X θ SpecialSet2 fun d => A 3 (c (A 3 (d + b)) + d + b)

variable (F : ℕ → ℕ) (S : Scheme2)
def IsBoundedContext {g : ℕ} (B : MixedDatum g) (R : ℕ) : Prop := isBoundedDatum B.D R ∧ isBoundedDatum B.IsDirectSumDecomposition R ∧ isBoundedDatum B.E R ∧ ∀ i, ReducedFourVertexData R (B.ρ (Pi.single i 1))
def layeredSizeAtMost {g M : ℕ} (a : LayeredIndex g M) (R : ℕ) : Prop := ZilberPink3.HasBoundedPresentation a.𝒟 R ∧ IsBoundedContext a.B R
def On2 (k : ℕ) (Q : ∀ g M (a : LayeredIndex g M), QuasiperiodicLift S a → ℕ → Prop) : Prop := ∀ g M, ZilberPink3.logT k g M → ∀ a f R, layeredSizeAtMost a R → Q g M a f R
def embeddingFactorizationBound : Prop := ∀ g M, ZilberPink3.logT 9 g M → ∀ a : LayeredIndex g M, ∃ f : QuasiperiodicLift S a, ∀ R, layeredSizeAtMost a R → natSmulCancels f.toFamily2 (F R)
def ExpansionContextExists2 : Prop := ∀ g (D : Datum2) R, g ≤ R → isBoundedDatum D R → ∃ B : MixedDatum g, B.D = D ∧ IsBoundedContext B (F R)
def AnalyticCurveCounting : Prop := On2 S 6 fun g M a _ R => ∀ (e : ℕ) (β : Type) (N : ℕ) (T : Finset (a.B.P a.r)) (l : a.B.P a.r → a.B.L a.r)
  (f : β → MvPolynomial (MixedShimura2.PreservesUpper g a.r M × Fin ((S.C a.B.D).r M)) ℂ), 0 < e → e ≤ R → 1 ≤ N → (∀ k, CoordDual Set.univ R (f k)) →
  (∀ p ∈ T, ZilberPink3.JordanSl2Decomposition p.1 ∧ LevelFunction a.B.D R p.2 ∧ IsAdmissibleExtension (l p) p ∧ SizeAtMost2 (l p) N ∧ ∀ k, eval (stateAt (MixedShimura2.co M) ((S.C a.B.D).θ M) p) (f k) = 0) →
  F R * (N : ℝ) ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, ∃ p' ∈ T, ∃ β' : ℂ → a.B.P a.r, LocalModelGrowth β' ∧ β' 0 = p ∧ p ∈ pairedLocus (l p') p' ∧
    (∀ t ∈ Metric.ball (0 : ℂ) 1, ∀ k, eval (stateAt (MixedShimura2.co M) ((S.C a.B.D).θ M) (β' t)) (f k) = 0) ∧
    ∀ k, TorsionMatrixCompatibility k p → (∀ t ∈ Metric.ball (0 : ℂ) 1, β' t ∈ pairedLocus k p) → Siegel2.HasTranscendenceDegreeAtMost (1 + hFinMod (k ⊓ l p') p) fun t => lexKey (β' t)
def LiftedCountingEstimates : Prop := On2 S 7 fun _ _ a f R => AdaptedValuationEstimates f.toFamily2 R (F R) ∧ ∀ e V, 0 < e → e ≤ R → IsCutOutByHomogeneousEquations f.toFamily2.X f.toFamily2.θ Set.univ R V → ∀ s ∈ a.B.X a.r,
  ∀ (k : ℕ) (N : ℝ) (T : Finset (a.B.P a.r)), 1 ≤ N →
    (∀ p ∈ T, p ∈ V ∧ f.toFamily2.sd p = k ∧ MixedShimura2.Special2.smallAdmissibleCorrespondence a.𝔲 N s.1 p.1 ∧ levelPowerOperator a.B.E N (a.B.flipFirstBlock p) (a.B.flipFirstBlock s)) →
    (∀ p ∈ T, ∀ q ∈ T, NonzeroScalarProportional (a.θ S p) (a.θ S q) → p = q) → F R * N ^ (1 / (e : ℝ)) < T.card → ∃ p ∈ T, IsOptimalAt f.toFamily2.X f.toFamily2.θ f.toFamily2.sp V p
def LiftedRelationBounds : Prop := On2 S 7 fun _ _ _ f R => BoundedDegreeAlgebraicRelations f.toFamily2 (F R)
def WeaklySpecialComplexity : Prop := On2 S 8 fun g M a _ R => ∀ (l : a.B.L a.r) x, IsAdmissibleExtension l x → SizeAtMost2 l R →
  coeffBound2 (F R) fun z : MixedShimura2.PreservesUpper g a.r M × Fin ((S.C a.B.D).r M) → ℂ => ∃ p ∈ levelOrbit M (pairedLocus l x), NonzeroScalarProportional (stateAt (MixedShimura2.co M) ((S.C a.B.D).θ M) p) z
def BoundedLocalDataPrimes : Prop := On2 S 8 fun _ _ a f R => coeffBound2 (F R) fun z : (f.toFamily2.κ → ℂ) × (Fin ((S.C a.B.E).r 3) → ℂ) => ∃ p ∈ a.B.X a.r, NonzeroScalarProportional (a.θ S p) z.1 ∧
  NonzeroScalarProportional ((S.C a.B.E).θ 3 (a.B.flipFirstBlock p)) z.2
def HeightGapAlternative : Prop := ∀ D R, isBoundedDatum D R → ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : ComplexSubfield) [NumberField k] ξ, ThetaCoordinatesOver (S.C D) y k ξ → (S.C D).Support2 k y' →
  H.Small2 D y (A ^ F R) ∨ LaurentPoly k (fun O => H.errorSubspace (S.C D) y O ∨
    (isInertConjugate (coordinateRatio ((S.C D).θ 3 y)) (coordinateRatio ((S.C D).θ 3 y')) O ∧ y' ∉ PureShimura2.orbitSet (D.level2 3) {y})) (ht ξ / A + A ^ F R)
def uniformIntegralSizeFromHeight : Prop := ∀ D R, isBoundedDatum D R → ∀ y (k : ComplexSubfield) [NumberField k] ξ (t : ℝ), ThetaCoordinatesOver (S.C D) y k ξ →
  LaurentPoly k (H.errorSubspace (S.C D) y) t → ht ξ ≤ F R * (logRootDiscriminant2 k + t + (Module.finrank ℚ k : ℝ) ^ 2)
def FieldExtensionHeightGap : Prop := ∀ D R, isBoundedDatum D R → ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : ComplexSubfield) [NumberField k₀] [NumberField k],
  (S.C D).Support2 k₀ y → k₀ ≤ k → (S.C D).Support2 k y' → levelPowerOperator D (A ^ F R) y y' ∨
    LaurentPoly k (isInertConjugate (coordinateRatio ((S.C D).θ 3 y)) (coordinateRatio ((S.C D).θ 3 y'))) (logRootDiscriminant2 k₀ / A + (A + Module.finrank ℚ k) ^ F R)
def FinalTheoremReduction : Prop := ∀ F S, StrongGrowth F → PureShimuraBounds2.ExplicitInequalities2 F S → HeightGapAlternative F S → uniformIntegralSizeFromHeight F S → PureShimuraBounds2.uniformHeightOrSubspace (hxPolar F) S
def LiftedSourceBounds : Prop := On2 S 8 fun _ _ _ f R => sourceThreeBounds f.toFamily2 R (F R)
def torsionLevelFromDescentBounds : Prop := On2 S 8 fun _ _ _ f R => levelFromHeightBound f.toFamily2 (F R)
def LiftedDescentTree : Prop := On2 S 9 fun _ _ _ f R => descentTreeExists f.toFamily2 F (F R)
def LiftedFinitenessCount : Prop := On2 S 9 fun _ _ _ f R => OptimalSubvarietyBounds2 f.toFamily2.X f.toFamily2.θ f.toFamily2.SpecialSet2 f.toFamily2.KernelTestBounds R (F R)
def TrivialUnipotentOptimal : Prop := On2 S 9 fun _ _ a f R => a.𝔲 = ⊥ → optimalBoundsOfDegree f.toFamily2.X f.toFamily2.θ f.toFamily2.SpecialSet2 fun δ => F (δ + R)
def TrivialUnipotentQualitative : Prop := ForAllSchemeCoordinates S fun _ r M 𝔲 B _ _ θ => 𝔲 = ⊥ → ∃ c, Monotone c ∧ optimalBoundsOfDegree (B.X r) θ (SpecialSet2 M 𝔲) c

section
variable {n g r : ℕ} {D : ActionCompatibilityData n} {μ₀ : Vec2 n ℂ} {B : MixedDatum g} {𝔲 : MixedShimura2.Sub r} (e : CoordinateRankEmbedding D μ₀ r B 𝔲)
def separatedImageBound (R : ℕ) : Prop := Small2 D R ∧ g + r ≤ R ∧ IsBoundedContext B R ∧ ReducedFourVertexData R e.α ∧ (∀ i, ReducedFourVertexData R (e.ρ (Pi.single i 1))) ∧ MixedShimura2.SpannedByBounded 𝔲 R
def CutOutCorrespondence {κ : Type} (θ : B.P r → κ → ℂ) (M : ℕ) (Γ : Subgroup (IntGL n)) (c : ℕ → ℕ) : Prop := ∀ δ,
  (∀ V, CutOutInWeight2 D.trivialValue2 μ₀ Γ δ V → IsCutOutByHomogeneousEquations (B.X r) θ Set.univ (c δ) (levelOrbit M (e.σ '' V))) ∧
  ∀ Z, IsCutOutByHomogeneousEquations (B.X r) θ Set.univ δ Z → CutOutInWeight2 D.trivialValue2 μ₀ Γ (c δ) {μ ∈ hermitianDomain2 D μ₀ | e.σ μ ∈ Z}
end
def boundedFactorizationOnMinimalSpaces : Prop := forAllPeriodPoints fun _ D μ₀ => ∀ R, ScaleAtLeast65536 R → Small2 D R → ∃ (g r : ℕ) (B : MixedDatum g) (𝔲 : MixedShimura2.Sub r) (e : CoordinateRankEmbedding D μ₀ r B 𝔲), separatedImageBound e (F R)
def CompatibleLevelSubgroup : Prop := forAllCoordinateEmbeddings fun _ D μ₀ _ _ _ _ e => ∀ R, separatedImageBound e R → ∀ M, 0 < M → (F R).factorial ∣ M → ∃ Γ, e.IsLevelCompatible M Γ ∧ Index2 D μ₀ Γ (F (R + M))
def EmbeddingUniformBounds : Prop := forAllCoordinateEmbeddings fun _ _ _ g _ B _ e => ∀ R M Γ, separatedImageBound e R → ZilberPink3.logT 9 g M → M ≤ R → e.IsLevelCompatible M Γ →
  CutOutCorrespondence e (stateAt (MixedShimura2.co M) ((S.C B.D).θ M)) M Γ fun δ => F (δ + R)
def EmbeddingQualitativeBounds : Prop := forAllCoordinateEmbeddings fun _ _ _ _ _ B _ e => Siegel2.EventuallyOnPositiveMultiples fun M => 3 ∣ M → ∀ Γ, e.IsLevelCompatible M Γ → ∃ c, Monotone c ∧
  CutOutCorrespondence e (stateAt (MixedShimura2.co M) ((S.C B.D).θ M)) M Γ c
def ComponentBoundsDescend : Prop := forAllPeriodPoints fun _ D μ₀ => ∀ Γ C, MixedShimura3.IsArithmeticSubgroup D μ₀ Γ → HasComponentBounds D.trivialValue2 μ₀ Γ C → HasComponentBounds D μ₀ Γ C
def ComponentBoundsTransfer : Prop := forAllPeriodPoints fun _ D μ₀ => ∀ Λ Γ R (C : ℕ → ℕ), ScaleAtLeast65536 R → Small2 D R → Index2 D μ₀ Λ R → Index2 D μ₀ Γ R → Monotone C →
  HasComponentBounds D μ₀ Λ C → HasComponentBounds D μ₀ Γ fun δ => A 1 (C (A 1 (δ + R)) + R)
def uniformFromCore : Prop := ComponentBoundsDescend → ComponentBoundsTransfer → ∀ F S, StrongGrowth F → (∀ R, ScaleAtLeast65536 R → F R ≤ ack 21 R) → embeddingFactorizationBound F S → boundedFactorizationOnMinimalSpaces F → CompatibleLevelSubgroup F → EmbeddingUniformBounds F S → TrivialUnipotentOptimal F S → AckermannComponentBoundsForm
def PureEmbeddingExists : Prop := forAllPeriodPoints fun _ D μ₀ => ∀ R, ScaleAtLeast65536 R → Small2 D R →
  (∀ x ∈ inducedMap D.L D.w ℚ 0, (∀ v ∈ inducedMap D.L D.w ℚ 1 ∪ inducedMap D.L D.w ℚ 2, ad D.L ℚ x *ᵥ v = 0) → x = 0) →
    ∃ (g r : ℕ) (B : MixedDatum g) (𝔲 : MixedShimura2.Sub r) (e : CoordinateRankEmbedding D μ₀ r B 𝔲), B.D.n = 0 ∧ separatedImageBound e (F R)
def PureEmbeddingBounds : Prop := forAllCoordinateEmbeddings fun _ _ _ g _ B _ e => B.D.n = 0 → ∀ R M Γ, separatedImageBound e R → ZilberPink3.logT 9 g M → M ≤ R → e.IsLevelCompatible M Γ →
  CutOutCorrespondence e (fun x => MixedShimura2.co M x.1) M Γ fun δ => F (δ + R)
def FaithfulActionReduction : Prop := ComponentBoundsDescend → ComponentBoundsTransfer → ∀ F, MonotoneWithAckermannLowerBound F → (∀ R, ScaleAtLeast65536 R → F R ≤ ack 10 R) → PureEmbeddingExists F → CompatibleLevelSubgroup F → PureEmbeddingBounds F → FaithfulActionComponentBoundsForm
def OptimalFinitenessFromBounds : Prop := ComponentBoundsDescend → ComponentBoundsTransfer → ∀ S, EmbeddingQualitativeBounds S → TrivialUnipotentQualitative S → QualitativeComponentBoundsForm
end ShimuraComponentBounds
