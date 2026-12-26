/- Reading edition
Formulates coordinate model requirements for mixed domains, including orbit descriptions,
dimension bounds, counting criteria, arithmetic conjugation, height estimates, and
comparisons of closed sets.
-/

import P.Shimura.I.IntegralChangeOfBasisStatements
import P.SpecialSubvarieties.L.LevelIndexedStatementFramework

set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
namespace MixedShimura3
open Matrix Complex PureShimura2 Filter
open Siegel2 (CoordinateFamily EventuallyOnPositiveMultiples NonzeroScalarProportional HasTranscendenceDegreeAtMost partitionEntropy)
open MixedShimura2.Special2 (ComplexSubfield coordinateRatio ht logRootDiscriminant2 LaurentPoly isInertConjugate hasSmallSubSpecial)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open MixedDatum
def _root_.MixedCoordinateModels.ForAllProductCoordinates (level8 : ℕ) (Q : ∀ (g r _M : ℕ) (_ : MixedShimura2.Sub r) (B : MixedDatum g) (κ : Type) [Fintype κ], (B.P r → κ → ℂ) → Prop) : Prop :=
  ZilberPink3.holdsForAllData level8 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ (B : MixedDatum g) (κ : Type) [Fintype κ] (θ : Vec2 B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 →
    Q g r M 𝔲 B _ (stateAt 𝒟.θ θ)
def _root_.MixedCoordinateModels.ForAllSchemeCoordinates (level8 : ℕ) (S : Scheme2) (Q : ∀ (g r _M : ℕ) (_ : MixedShimura2.Sub r) (B : MixedDatum g) (κ : Type) [Fintype κ], (B.P r → κ → ℂ) → Prop) : Prop :=
  ZilberPink3.holdsForAllData level8 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ B : MixedDatum g, Q g r M 𝔲 B _ (stateAt 𝒟.θ ((S.C B.D).θ M))
def _root_.MixedCoordinateModels.ProductModelAndOrbitCriterion (level8 : ℕ) : Prop := MixedCoordinateModels.ForAllProductCoordinates level8 fun _ r M 𝔲 B _ _ θ => (∃ 𝒯, Siegel2.F.ImportedModel (B.X r) θ 𝒯) ∧
  ∀ x ∈ B.X r, ∀ z ∈ B.X r, NonzeroScalarProportional (θ x) (θ z) ↔ z ∈ levelOrbit M (pairedLocus (MixedShimura2.modular_uniform_below_budget _ 𝔲, ⊥) x)
def _root_.MixedCoordinateModels.SliceSubvarietyAndDimension (level8 : ℕ) : Prop := MixedCoordinateModels.ForAllProductCoordinates level8 fun g r M 𝔲 B _ _ θ => ∀ l x, TorsionMatrixCompatibility l x → MixedShimura2.modular_uniform_below_budget g 𝔲 ≤ l.1 →
  Siegel2.F.Subvariety2 (B.X r) (Siegel2.F.coordForm θ) (levelOrbit M (pairedLocus l x)) ∧
    Siegel2.F.dim (B.X r) (Siegel2.F.coordForm θ) (levelOrbit M (pairedLocus l x)) + Module.finrank ℚ 𝔲 = hFinMod l x
def _root_.MixedCoordinateModels.CurveTranscendenceBound (level8 : ℕ) : Prop := ∀ g, ZilberPink3.holdsAtLevel level8 g fun M => 3 ∣ M → ∀ r (B : MixedDatum g) (κ : Type) [Fintype κ] (θ : Vec2 B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 →
  ∀ (x : ℂ → B.P r) c₀, LocalModelGrowth x → (∀ t ∈ Metric.ball (0 : ℂ) 1, stateAt (MixedShimura2.co M) θ (x t) c₀ ≠ 0) →
  ∃ l, TorsionMatrixCompatibility l (x 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, x t ∈ pairedLocus l (x 0)) ∧ ∀ a b,
    HasTranscendenceDegreeAtMost a (fun t => Sum.elim (partitionEntropy (fun t => (x t).1) t) (B.D.co B.D.y₀ (x t).2)) →
    HasTranscendenceDegreeAtMost b (fun t => Siegel2.F.embed2 (stateAt (MixedShimura2.co M) θ) c₀ (x t)) → hFinMod l (x 0) + 1 ≤ a + b
def _root_.MixedCoordinateModels.CountingImpliesPositiveDimensionalLift (level8 : ℕ) : Prop := MixedCoordinateModels.ForAllProductCoordinates level8 fun _ r M 𝔲 B _ _ θ => ∀ V (ε : ℝ), Siegel2.F.Closed2 (B.X r) (Siegel2.F.coordForm θ) V → 0 < ε → ∃ C : ℝ,
  ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ F, p ∈ V ∧ Siegel2.F.dim (B.X r) (Siegel2.F.coordForm θ) (toFamily2 M 𝔲 p) = k ∧ MixedShimura2.Special2.smallAdmissibleCorrespondence 𝔲 N s.1 p.1 ∧ levelPowerOperator B.E N (B.flipFirstBlock p) (B.flipFirstBlock s)) →
    (∀ p ∈ F, ∀ q ∈ F, NonzeroScalarProportional (θ p) (θ q) → p = q) → C * N ^ ε < F.card → ∃ p ∈ F, Siegel2.F.IsOptimalAt (B.X r) θ (toFamily2 M 𝔲) V p
def _root_.MixedCoordinateModels.ProductFamilyBoundCriterion (level8 : ℕ) : Prop := MixedCoordinateModels.ForAllProductCoordinates level8 fun _ r M 𝔲 B _ _ θ => Siegel2.F.largeCountForcesFamily (B.X r) θ (toFamily2 M 𝔲) (KernelTestBounds M)
def _root_.MixedCoordinateModels.SchemeSpecializationData (level8 : ℕ) (S : Scheme2) : Prop := MixedCoordinateModels.ForAllSchemeCoordinates level8 S fun _ r M 𝔲 B _ _ θ => ∃ ζ, IsAlgebraic ℚ ζ ∧ Siegel2.F.Spec (B.X r) θ (SpecialSet2 M 𝔲) (toFamily2 M 𝔲) (KernelTestBounds M) ζ
def _root_.MixedCoordinateModels.PolynomialBoundOrSmallConjugate (level8 : ℕ) (S : Scheme2) : Prop := MixedCoordinateModels.ForAllSchemeCoordinates level8 S fun _ r M 𝔲 B _ _ θ => ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K →
  Siegel2.F.Closed2 (B.X r) (Siegel2.F.formsOver θ K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V, Siegel2.F.BoundedAlgebraicDegree K d (θ p) →
    ¬ Siegel2.F.IsOptimalAt (B.X r) θ (toFamily2 M 𝔲) V p → KernelTestBounds M (toFamily2 M 𝔲 p) (c * d ^ k) ∨ ∃ (σ : ℂ ≃+* ℂ) (p' : B.P r), (∀ a ∈ K, σ a = a) ∧
      Siegel2.F.GaloisRelated (B.X r) θ σ p p' ∧ (hasSmallSubSpecial 𝔲 c p'.1 ∨ H.Small2 B.D p'.2 c)
end MixedShimura3
end
noncomputable section
namespace MixedShimura3
open Matrix Complex PureShimura2 Filter Topology Metric MvPolynomial MixedDatum
open Siegel2 (CoordinateFamily NonzeroScalarProportional HasTranscendenceDegreeAtMost partitionEntropy)
open Siegel2.F (coordForm formsOver AlgNumbers)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def _root_.MixedCoordinateModels.ClosedPullbackFromCombinedDomain (level8 : ℕ) : Prop := MixedCoordinateModels.ForAllProductCoordinates level8 fun _ r _ _ B _ _ θ => ∀ W, LinearGroup.approxClosure B.E 3 W → Siegel2.F.Closed2 (B.X r) (coordForm θ) {x ∈ B.X r | B.flipFirstBlock x ∈ W}
def _root_.MixedCoordinateModels.SchemeConjugationCompatibility (level8 : ℕ) (S : Scheme2) : Prop := MixedCoordinateModels.ForAllSchemeCoordinates level8 S fun _ r _ _ B _ _ θ => ∃ ζ : ℂ, IsAlgebraic ℚ ζ ∧ ∀ σ : ℂ ≃+* ℂ, σ ζ = ζ → ∀ x ∈ B.X r,
  (∃ x', Siegel2.F.GaloisRelated (B.X r) θ σ x x') ∧ ∀ x', Siegel2.F.GaloisRelated (B.X r) θ σ x x' → ∃ u, (S.C B.E).GaloisCompatibleData σ (B.flipFirstBlock x) (B.flipFirstBlock x') u
def _root_.MixedCoordinateModels.CurveCriterionForLift (level8 : ℕ) : Prop := MixedCoordinateModels.ForAllProductCoordinates level8 fun g r M 𝔲 B _ _ θ => ∀ V (Z : MixedShimura2.coefficientSpace g r M 𝔲) (x : ℂ → B.P r), Siegel2.F.Closed2 (B.X r) (coordForm θ) V → LocalModelGrowth x →
  (x 0).1 ∈ Z.CoordPolynomial → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ V ∧ (x t).1 ∈ Z.Z) →
  (∀ l, TorsionMatrixCompatibility l (x 0) → (∀ t ∈ ball (0 : ℂ) 1, x t ∈ pairedLocus l (x 0)) → HasTranscendenceDegreeAtMost (1 + hFinMod (l ⊓ specialHull 𝔲 (x 0)) (x 0)) fun t => lexKey (x t)) →
    Siegel2.F.IsOptimalAt (B.X r) θ (toFamily2 M 𝔲) V (x 0)
def _root_.MixedCoordinateModels.FiberConditionOfNoLift (level8 : ℕ) : Prop := MixedCoordinateModels.ForAllProductCoordinates level8 fun _ r M 𝔲 B _ _ θ => ∀ V, Siegel2.F.Closed2 (B.X r) (coordForm θ) V → ∀ p ∈ V,
  ¬ Siegel2.F.IsOptimalAt (B.X r) θ (toFamily2 M 𝔲) V p → MixedShimura2.Special2.analyticCurvesStayInSpecial 𝔲 {T | (T, p.2) ∈ V} p.1
def _root_.MixedCoordinateModels.ForAllBaseCoordinates (level8 : ℕ) (Q : ∀ (g r M : ℕ) (𝔲 : MixedShimura2.Sub r) (_ : MixedShimura2.AsympMonotone g r M 𝔲) (B : MixedDatum g) (κ : Type) [Fintype κ], (Vec2 B.D.n ℝ → κ → ℂ) → Prop) : Prop :=
  ZilberPink3.holdsForAllData level8 fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ (B : MixedDatum g) (κ : Type) [Fintype κ] (θ : Vec2 B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 → Q g r M 𝔲 𝒟 B κ θ
def _root_.MixedCoordinateModels.CoordinateComparisonAndActionGraphs (level8 : ℕ) : Prop := MixedCoordinateModels.ForAllBaseCoordinates level8 fun g r M 𝔲 𝒟 B _ _ θ => (∃ 𝒯, Siegel2.F.ImportedModel (B.X r) (stateAt (MixedShimura2.co M) θ) 𝒯) ∧
  (∀ K : Subfield ℂ, (∀ W, Siegel2.F.Closed2 (B.X r) (formsOver (stateAt 𝒟.θ θ) K) W ↔
      Siegel2.F.Closed2 (B.X r) (formsOver (stateAt (MixedShimura2.co M) θ) K) W ∧ ∀ x ∈ W, pairedLocus (MixedShimura2.modular_uniform_below_budget g 𝔲, ⊥) x ⊆ W) ∧
    ∀ x ∈ B.X r, MixedShimura2.growthRate K (stateAt 𝒟.θ θ x) ≤ MixedShimura2.growthRate K (stateAt (MixedShimura2.co M) θ x) ∧
      MixedShimura2.growthRate K (stateAt (MixedShimura2.co M) θ x) ≤ MixedShimura2.growthRate K (stateAt 𝒟.θ θ x) + Module.finrank ℚ 𝔲 ∧
      (pairedLocus (MixedShimura2.modular_uniform_below_budget g 𝔲, ⊥) x ⊆ Siegel2.F.pointClosureOver (B.X r) (stateAt (MixedShimura2.co M) θ) K x →
        MixedShimura2.growthRate K (stateAt (MixedShimura2.co M) θ x) = MixedShimura2.growthRate K (stateAt 𝒟.θ θ x) + Module.finrank ℚ 𝔲)) ∧
  ∀ γ, MixedShimura2.FixesLowVectors γ → ∀ δ ∈ B.D.level2 3, Siegel2.F.IsZeroLocusCorrespondence (B.X r) (coordForm (stateAt 𝒟.θ θ)) fun x z => x ∈ B.X r ∧ z = modularAction γ δ x
def _root_.MixedCoordinateModels.LevelSaturatedSlicesClosed (level8 : ℕ) : Prop := ∀ g, ZilberPink3.holdsAtLevel level8 g fun M => ∀ r (𝔩 : Siegel2.Lie (g + r)) T, MixedShimura2.TorsionMatrixCompatibility 𝔩 T →
  Siegel2.F.Closed2 (MixedShimura2.siegelBlockMatrices g r) (coordForm (MixedShimura2.co M)) (Siegel2.orbitSet (MixedShimura2.degree_closure_realization g r M) (MixedShimura2.lieLocus 𝔩 T))
def _root_.MixedCoordinateModels.CountableFieldSliceGrowthBound (level8 : ℕ) : Prop := MixedCoordinateModels.ForAllBaseCoordinates level8 fun _ r M _ _ B _ _ θ => ∀ (l : B.L r) x, TorsionMatrixCompatibility l x → ∃ K : Subfield ℂ, Countable K ∧
  ∀ z ∈ pairedLocus l x, MixedShimura2.growthRate K (stateAt (MixedShimura2.co M) θ z) ≤ hFinMod l x
def _root_.MixedCoordinateModels.SliceDimensionReduction (level8 : ℕ) : Prop := frameTransportUnderBasisChange → SpecialSubvarietyAxioms → SpecialLocalParametrization → MixedCoordinateModels.CoordinateComparisonAndActionGraphs level8 → LocalFinitenessOfTranslates → MixedCoordinateModels.CountableFieldSliceGrowthBound level8 → MixedCoordinateModels.SliceSubvarietyAndDimension level8
def _root_.MixedCoordinateModels.SchemeSpecializationReduction (level8 : ℕ) : Prop := GaloisTransportOfLieDomains → frameTransportUnderBasisChange → FundamentalSetCover → SpecialSubvarietyAxioms → SpecialLocalParametrization → AnalyticCountableUnionCriterion → BoundedComplexityFiniteness → MixedCoordinateModels.ProductModelAndOrbitCriterion level8 → MixedCoordinateModels.CoordinateComparisonAndActionGraphs level8 → MixedCoordinateModels.SliceSubvarietyAndDimension level8 → SpecialPointDensity → SpecialThetaRatiosAlgebraic → ∀ S, MixedCoordinateModels.SchemeConjugationCompatibility level8 S → MixedCoordinateModels.SchemeSpecializationData level8 S
def _root_.MixedCoordinateModels.ProductCorrespondenceClosedOverField (level8 : ℕ) : Prop := ∀ g, ZilberPink3.holdsAtLevel level8 g fun M => 3 ∣ M → ∀ r 𝔲 otherSub (𝒟 : MixedShimura2.AsympMonotone g r M 𝔲) (otherMono : MixedShimura2.AsympMonotone g r M otherSub) (B B' : MixedDatum g) (E₂ : Datum2) e₂ 𝔥 G
  (κ κ' : Type) [Fintype κ] [Fintype κ'] (θ : Vec2 B.D.n ℝ → κ → ℂ) (θ' : Vec2 B'.D.n ℝ → κ' → ℂ) 𝒯 blockFamily2 (K : Subfield ℂ),
  LinearGroup.IsProductDatum (E := E₂) e₂ → B.D.Base M θ 𝒯 → B'.D.Base M θ' blockFamily2 → AlgNumbers ≤ K → (∀ y, B.D.IsSpecialPoint y → ∀ i j, θ y i / θ y j ∈ K) →
  (∀ y, B'.D.IsSpecialPoint y → ∀ i j, θ' y i / θ' y j ∈ K) → (∀ Y, MixedShimura2.IsAdmissibleExtension 𝔥 Y → ∃ T T', Y = MixedShimura2.reindexedBlockDiagonal T T' ∧
    ∀ Z ∈ MixedShimura2.lieLocus (MixedShimura2.modular_uniform_below_budget g 𝔲) T, ∀ Z' ∈ MixedShimura2.lieLocus (MixedShimura2.modular_uniform_below_budget g otherSub) T', MixedShimura2.IsAdmissibleExtension 𝔥 (MixedShimura2.reindexedBlockDiagonal Z Z')) →
  Siegel2.F.Closed2 (B.X r ×ˢ B'.X r) (formsOver (fun x (i : _ × _) => stateAt 𝒟.θ θ x.1 i.1 * stateAt otherMono.θ θ' x.2 i.2) K)
    {p ∈ B.X r ×ˢ B'.X r | ∃ z ∈ levelOrbit M {p.1}, ∃ z' ∈ levelOrbit M {p.2}, ExplicitAbc B B' e₂ 𝔥 G z z'}
def _root_.MixedCoordinateModels.CountingAndFamilyBoundReduction (level8 : ℕ) : Prop := ExpansionContextExists → frameTransportUnderBasisChange → FundamentalSetCover → SpecialSubvarietyAxioms → AnalyticCountableUnionCriterion → MixedCoordinateModels.ProductModelAndOrbitCriterion level8 → MixedCoordinateModels.CoordinateComparisonAndActionGraphs level8 → MixedCoordinateModels.SliceSubvarietyAndDimension level8 → ProductCompatibility4 → MixedCoordinateModels.CurveCriterionForLift level8 → CountingGivesAnalyticCurve → MixedCoordinateModels.CountingImpliesPositiveDimensionalLift level8 ∧ MixedCoordinateModels.ProductFamilyBoundCriterion level8
def _root_.MixedCoordinateModels.ForAllSchemeFamilies (level8 : ℕ) (Q : ∀ (S : Scheme2) (g M : ℕ), (∀ a : LayeredIndex g M, QuasiperiodicLift S a) → LayeredIndex g M → Prop) : Prop :=
  ∀ (S : Scheme2) g, ZilberPink3.holdsAtLevel level8 g fun M => 3 ∣ M → ∀ f a, Q S g M f a
def _root_.MixedCoordinateModels.SliceCorrespondenceWithDimension (level8 : ℕ) : Prop := MixedCoordinateModels.ForAllSchemeFamilies level8 fun _ g M f a => ∀ (l : a.B.L a.r) x₀, TorsionMatrixCompatibility l x₀ → MixedShimura2.modular_uniform_below_budget g a.𝔲 ≤ l.1 →
  ∃ 𝔮 ambientLie uPrime2 hAsymp t, ∃ (E' : Datum2), ∃ e', ∃ h : LinearGroup.IsProductDatum (E := E') e', MixedShimura2.AdmissibleLieDecomposition 𝔮 l.1 ambientLie uPrime2 ∧
    (∀ x, TorsionMatrixCompatibility l x → MixedShimura2.IsAdmissibleExtension 𝔮 x.1 ∧ hFinMod l x = hFinMod l x₀ ∧ ∃ x', BoxRow l ambientLie t x x') ∧
    ∃ R : (f a).toFamily2.IsTranslationBound (f ⟨a.r, uPrime2, hAsymp, a.B.up h⟩).toFamily2, R.lam + Module.finrank ℚ a.𝔲 = hFinMod l x₀ ∧ ∀ p ∈ a.B.X a.r, ∀ p' ∈ (a.B.up h).X a.r,
      R.R p p' ↔ ∃ x ∈ levelOrbit M {p}, ∃ x' ∈ levelOrbit (B := a.B.up h) M {p'}, BoxRow l ambientLie t x x'
def _root_.MixedCoordinateModels.FamilyCriterionAndCountableCover (level8 : ℕ) : Prop := MixedCoordinateModels.ForAllProductCoordinates level8 fun _ r M 𝔲 B _ _ θ => Siegel2.F.hasSpecialClosure (B.X r) (coordForm θ) (uniformAuxiliaryCoordinateData M 𝔲) ∧ ∀ W (𝒞 : Set (Set (B.P r))),
  Siegel2.F.Subvariety2 (B.X r) (coordForm θ) W → 𝒞.Countable → (∀ Z ∈ 𝒞, Siegel2.F.Closed2 (B.X r) (coordForm θ) Z) → W ⊆ ⋃₀ 𝒞 → ∃ Z ∈ 𝒞, W ⊆ Z
end MixedShimura3
end
noncomputable section
namespace MixedShimura3
open Matrix Complex PureShimura2 Filter Topology Metric MvPolynomial MixedDatum
open Siegel2 (CoordinateFamily NonzeroScalarProportional HasTranscendenceDegreeAtMost SymplecticIndex)
open Siegel2.AnalyticUniformization (archimedeanSum sym isLieSubalgebra)
open Siegel2.F (coordForm embed2)
open PureShimura2.FunctionalTranscendence (ActionDatum Uniform2 LocalChartModel PolarizedVariationData IsEquivariantSheetCover ParameterFiberPair conjAction3)
open MixedShimura2.Special2 (ComplexSubfield coordinateRatio ht logRootDiscriminant2 LaurentPoly isInertConjugate)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def _root_.MixedCoordinateModels.UniformFiberHeightBound (level8 : ℕ) : Prop := ZilberPink3.holdsForAllData level8 fun g r M 𝔲 𝒟 => ∀ (μ : Type) [Fintype μ] (𝒢 : Finset (MvPolynomial (μ ⊕ Fin 𝒟.n) ℤ)),
  (∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) → ∃ C : ℝ,
  ∀ (k k₁ : ComplexSubfield) [NumberField k] [NumberField k₁] (a : μ → k) V,
    V = {p ∈ MixedShimura2.siegelBlockMatrices g r | ∀ F ∈ 𝒢, aeval (Sum.elim (fun i => (a i : ℂ)) (𝒟.θ p)) F = 0} → ∀ T ∈ V, ∀ y (t : ℝ),
    MixedShimura2.Special2.seq2 M ∈ k → (∀ i, coordinateRatio (𝒟.θ T) i ∈ k) → MixedShimura2.Special2.specializationData4 M T k₁ y → MixedShimura2.Special2.IsPlaneNorm M 𝔲 T → MixedShimura2.Special2.analyticCurvesStayInSpecial 𝔲 V T →
    LaurentPoly k (MixedShimura2.Special2.DiagonalTorsion M 𝔲 T) t → ht y ≤ C * (logRootDiscriminant2 k + t + Module.finrank ℚ k + ht a)
end MixedShimura3
end
noncomputable section
namespace MixedShimura3
open Matrix Complex PureShimura2 Filter Topology MixedDatum
open Siegel2 (CoordinateFamily NonzeroScalarProportional)
open Siegel2.F (coordForm)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
def _root_.MixedCoordinateModels.ForAllEmbeddedDomainCoordinates (level8 : ℕ) (Q : ∀ (n : ℕ) (D : ActionCompatibilityData n) (_ : Vec2 n ℂ) (κ : Type) [Fintype κ], (Vec2 n ℂ → κ → ℂ) → Subgroup (IntGL n) → Prop) : Prop :=
  MixedCoordinateModels.ForAllProductCoordinates level8 fun _ r M 𝔲 B κ _ θ => ∀ n D μ₀ (e : CoordinateRankEmbedding D μ₀ r B 𝔲) Γ, μ₀ ∈ periodPoints2 D → e.IsLevelCompatible M Γ → Q n D μ₀ κ (fun μ => θ (e.σ μ)) Γ
def _root_.MixedCoordinateModels.CoordinateClosedImpliesGrowthClosed (level8 : ℕ) : Prop := MixedCoordinateModels.ForAllEmbeddedDomainCoordinates level8 fun _ D μ₀ _ _ Θ _ => ∀ W, Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (coordForm Θ) W → Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (polynomialGrowthFunctions D μ₀) W
def _root_.MixedCoordinateModels.FormClosedImpliesCoordinateClosed (level8 : ℕ) : Prop := MixedCoordinateModels.ForAllEmbeddedDomainCoordinates level8 fun _ D μ₀ _ _ Θ Γ => ∀ W, Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (forms2 D μ₀ Γ) W → Siegel2.F.Closed2 (hermitianDomain2 D μ₀) (coordForm Θ) W
end MixedShimura3
end
namespace MixedCoordinateModels
def UniformLevelExistenceCondition (level8 : ℕ) : Prop := ∀ g, ZilberPink3.holdsAtLevel level8 g fun M => ∀ r, MixedShimura2.Special2.placeCountOrCorrespondence g r M fun _ _ _ => True
structure OptimalSubvarietyHypotheses2 (level8 : ℕ) : Prop where
  (good : MixedShimura2.growthFunctionExists level8) (hKappaInput : MixedShimura2.datumExists level8) (pair : MixedShimura2.pairRelationEquations level8) (as : MixedShimura2.transcendenceLowerBound level8)
end MixedCoordinateModels
