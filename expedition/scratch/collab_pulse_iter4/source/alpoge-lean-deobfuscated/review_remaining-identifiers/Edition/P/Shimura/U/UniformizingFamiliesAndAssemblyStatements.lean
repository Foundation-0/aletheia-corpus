/- Reading edition
Defines uniformizing family data with group actions, integral representations and
polynomial matrix inverses, then states chart existence, analytic vector field, height
comparison and bracket transfer properties plus their implication chains.
-/

import P.Shimura.E.ExpansionContextSpecialStructure
import P.PureShimura.Z.ZilberPinkStructuralHypotheses
import P.PureShimura.F.FinitenessEstimateStatements
import P.PureShimura.T.ThetaHeightBoundStatementInterfaces
import P.MixedShimura.A.AlgebraicAnalyticUniformizationConditions

set_option autoImplicit false
noncomputable section
namespace MixedShimura3
open Matrix Complex PureShimura2 Filter Topology Metric MvPolynomial MixedDatum
open Siegel2 (CoordinateFamily NonzeroScalarProportional HasTranscendenceDegreeAtMost SymplecticIndex)
open Siegel2.AnalyticUniformization (archimedeanSum sym isLieSubalgebra)
open Siegel2.F (coordForm embed2)
open PureShimura2.FunctionalTranscendence (ActionDatum Uniform2 LocalChartModel PolarizedVariationData IsEquivariantSheetCover ParameterFiberPair conjAction3)
open MixedShimura2.Special2 (ComplexSubfield coordinateRatio ht logRootDiscriminant2 LaurentPoly isInertConjugate)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

structure UniformizingFamily {g : ℕ} (B : MixedDatum g) (r L M : ℕ) where
  c : FunctionalTranscendence.ThetaCoordinateChange B.D
  ε : MixedShimura2.degree_closure_realization g r L →* ℤˣ
  a : MixedShimura2.degree_closure_realization g r L × B.D.level2 M → (archimedeanSum (g + r) ⊕ Fin c.N → ℂ) → archimedeanSum (g + r) ⊕ Fin c.N → ℂ
  ρ : MixedShimura2.degree_closure_realization g r L × B.D.level2 M →* Matrix (SymplecticIndex (g + r) ⊕ Fin B.D.n) (SymplecticIndex (g + r) ⊕ Fin B.D.n) ℤ
  (WeightControlled AdmissibleSubspaceSequence : Matrix (SymplecticIndex (g + r) ⊕ Fin B.D.n) (SymplecticIndex (g + r) ⊕ Fin B.D.n) (MvPolynomial (archimedeanSum (g + r) ⊕ Fin c.N) ℂ))
  op : IsOpen {v : archimedeanSum (g + r) ⊕ Fin c.N → ℂ | v ∘ .inl ∈ MixedShimura2.AnalyticUniformization.HasEqualityFactorization g r ∧ v ∘ .inr ∈ c.Ω}
  law : ∀ v ∈ {v : archimedeanSum (g + r) ⊕ Fin c.N → ℂ | v ∘ .inl ∈ MixedShimura2.AnalyticUniformization.HasEqualityFactorization g r ∧ v ∘ .inr ∈ c.Ω}, a 1 v = v ∧ ∀ γ,
    a γ v ∈ {v : archimedeanSum (g + r) ⊕ Fin c.N → ℂ | v ∘ .inl ∈ MixedShimura2.AnalyticUniformization.HasEqualityFactorization g r ∧ v ∘ .inr ∈ c.Ω} ∧ AnalyticAt ℂ (a γ) v ∧
      ∀ δ, a (δ * γ) v = a δ (a γ v)
  inv : AdmissibleSubspaceSequence * WeightControlled = 1 ∧ fromBlocks (fromBlocks 0 0 0 1 : Siegel2.MatrixFamily (g + r) ℂ) 0 0 (B.D.bracket2 B.D.y₀) *
    fromBlocks (fromBlocks 0 0 0 1 : Siegel2.MatrixFamily (g + r) ℂ) 0 0 (B.D.bracket2 B.D.y₀) = fromBlocks (fromBlocks 0 0 0 1) 0 0 (B.D.bracket2 B.D.y₀)
  ha : ∀ γ v, a γ v = Sum.elim (Siegel2.AnalyticUniformization.act5 γ.1.1 (v ∘ .inl)) (c.cd (act2 γ.2.1 (c.pt (v ∘ .inr)))) ∧
    ρ γ = fromBlocks ((ε γ.1 : ℤ) • γ.1.1.1) 0 0 γ.2.1.1
  hT : ∀ v, WeightControlled.map (eval v) = fromBlocks (fromBlocks 1 (sym (v ∘ .inl)) 0 1) 0 0 (B.D.e2 (c.B *ᵥ v ∘ .inr)) ∧
    AdmissibleSubspaceSequence.map (eval v) = fromBlocks (fromBlocks 1 (-sym (v ∘ .inl)) 0 1) 0 0 (B.D.e2 (-(c.B *ᵥ v ∘ .inr)))
section
variable {g r L M : ℕ} {B : MixedDatum g} (G : UniformizingFamily B r L M)
abbrev UniformizingFamily.interp : ActionDatum := ⟨_, _, _, _, G.a, G.ρ, G.WeightControlled, G.AdmissibleSubspaceSequence, _, G.op, G.law, G.inv⟩
def UniformizingFamily.point2 (v : archimedeanSum (g + r) ⊕ Fin G.c.N → ℂ) : B.P r := (sym (v ∘ .inl), G.c.pt (v ∘ .inr))
end
def ForAllUniformizingFamilies (Q : ∀ (g r L M : ℕ) (B : MixedDatum g), UniformizingFamily B r L M → Prop) : Prop := ∀ g, Siegel2.EventuallyOnPositiveMultiples fun L => ∀ r M B G, 3 ∣ L → 0 < M → 3 ∣ M → Q g r L M B G
def FamilyExistsForCharacter : Prop := ∀ g r L M (B : MixedDatum g) ε, ∃ G : UniformizingFamily B r L M, G.ε = ε
def LocalChartFamilyExists : Prop := ∀ g r L M M' (B : MixedDatum g) c₀ (X : MixedShimura2.AnalyticUniformization.ThetaCoordinateChange g r M' L c₀) (κ : Type) [Fintype κ] (θ : Vec2 B.D.n ℝ → κ → ℂ) 𝒯 k₀,
  0 < M → 3 ∣ M → B.D.Base M θ 𝒯 → ∀ x ∈ B.X r, Siegel2.AnalyticUniformization.upperTriangularCoords x.1 ∈ X.U.Ω → θ x.2 k₀ ≠ 0 →
  ∃ (G : UniformizingFamily B r L M) (U : Uniform2 G.interp (Fin X.n ⊕ Option κ)) (v₁ : _) (C : LocalChartModel U v₁), G.point2 v₁ = x ∧ U.Γ = ⊤ ∧ FunctionalTranscendence.SeparatedByPoints U ∧
    (∃ P, FunctionalTranscendence.IsDefiningPrime U P) ∧ (∀ v ∈ U.Ω, v ∘ .inl ∈ X.U.Ω ∧ U.x v ∘ .inl = X.U.x (v ∘ .inl) ∧ θ (G.point2 v).2 k₀ ≠ 0 ∧
      ∀ k, U.x v (.inr (some k)) = embed2 θ k₀ (G.point2 v).2 k) ∧ (∀ p, ∃ k, C.f (.inr p) = .inr (some k)) ∧
    (∀ p, C.f (.inl p) = .inl (X.C.f p)) ∧ ∀ v ∈ C.W, ∃ Y, C.G v = fromBlocks (X.C.baseForm (v ∘ .inl)) 0 0 Y
def FamilyPointRealization : Prop := ForAllUniformizingFamilies fun _ _ _ _ B G => ∃ R : H.pairConsistencyIndicator B.E G.interp, ∀ j v, R.pt j v = B.flipFirstBlock (G.point2 v)
def FamilyRepresentationBlockForm : Prop := ForAllUniformizingFamilies fun g _ _ _ B G => ∃ R : PolarizedVariationData G.interp ((SymplecticIndex g ⊕ Fin B.D.n) ⊕ Unit),
  (∀ γ, R.ρ γ = fromBlocks (fromBlocks (MixedShimura2.castBlock γ.1.1.1) 0 0 γ.2.1.1) 0 0 1) ∧
    ∀ v, R.K v = fromBlocks (fromBlocks (Siegel2.hcLe2 (MixedShimura2.tau2 (G.point2 v).1)) 0 0 ((2 : ℝ) • ad B.D.L ℝ (G.point2 v).2)) 0 0 0
def ConnectedSetSubspaceCriterion : Prop := ForAllUniformizingFamilies fun _ _ _ _ B G => ∀ (d e : Type) [Fintype d] [Fintype e] (h : MvPolynomial d ℂ) (S : Set (ParameterFiberPair G.interp d e)) Γ
  (𝔥 : Submodule ℂ (FunctionalTranscendence.MatrixFamily G.interp ℂ)), IsEquivariantSheetCover h S Γ → IsConnected S → isLieSubalgebra 𝔥 → (∀ γ ∈ Γ, Siegel2.AnalyticUniformization.isInertConjugate 𝔥 (conjAction3 ℂ γ)) →
  (∀ b ∈ 𝔥, b.toBlocks₁₂ = 0 ∧ b.toBlocks₂₁ = 0) → ∃ U : RationalSubspace B.E.n, (∀ p ∈ S, B.E.IsMinimalLie U (B.flipFirstBlock (G.point2 p.2.1)) ∧
    ∀ q ∈ S, B.flipFirstBlock (G.point2 q.2.1) ∈ B.E.subspaceSlice U (B.flipFirstBlock (G.point2 p.2.1))) ∧
    ∀ a, LinearGroup.prob B.e 0 a ∈ U → fromBlocks 0 0 0 ((ad B.D.L ℚ a).map (Rat.cast : ℚ → ℂ)) ∈ 𝔥
def FamilyCriterionAssembly : Prop := FunctionalTranscendence.CommutatorSpanStatement → H.ConnectedCoverTranscendence → FamilyPointRealization → FamilyRepresentationBlockForm → ConnectedSetSubspaceCriterion
def UniformizationFromInputs : Prop := MixedShimura2.AnalyticUniformization.FiniteChartCover2 → MixedShimura2.AnalyticUniformization.LieEnvelopeDimensionCondition → FunctionalTranscendence.NormalizedEvaluationBound → FunctionalTranscendence.ImplicitDataFromFrame → FunctionalTranscendence.SectionDataFromImplicit → FunctionalTranscendence.uniformLevelBound → SpecialSubvarietyAxioms → AnalyticCountableUnionCriterion → ProjectionDimensionBound → LocalChartFamilyExists → ConnectedSetSubspaceCriterion → CurveTranscendenceBound

def AnalyticVectorFieldData : Prop := ForAllBaseCoordinates fun g r M _ _ B κ _ θ => ∃ L, ∃ G : UniformizingFamily B r L M, ∀ x₁ ∈ B.X r, ∃ (c₀ : MixedShimura2.PreservesUpper g r M × κ) (m : ℕ) (e : MixedShimura2.PreservesUpper g r M × κ → Fin m)
  (Ω : Set (FunctionalTranscendence.Point3 G.interp)) (φ : FunctionalTranscendence.Point3 G.interp → Fin m → ℂ) (H : FunctionalTranscendence.Point3 G.interp → FunctionalTranscendence.MatrixFamily G.interp ℂ) (X : FunctionalTranscendence.archimedeanSum G.interp → FunctionalTranscendence.Point3 G.interp → FunctionalTranscendence.Point3 G.interp)
  (a : FunctionalTranscendence.archimedeanSum G.interp → Fin m → MvPolynomial (Fin m) ℂ) (C : FunctionalTranscendence.archimedeanSum G.interp → FunctionalTranscendence.MatrixFamily G.interp (MvPolynomial (Fin m) ℂ)) (h : B.P r → ℂ),
  h ∈ coordForm (stateAt (MixedShimura2.co L) θ) ∧ h x₁ ≠ 0 ∧ Ω = {v ∈ G.interp.X | h (G.point2 v) ≠ 0} ∧ AnalyticOnNhd ℂ φ Ω ∧
  (∀ z, (∀ f, (∀ v ∈ Ω, eval (φ v) f = 0) → eval z f = 0) → z ∈ φ '' Ω) ∧ ∀ v ∈ Ω, stateAt (MixedShimura2.co M) θ (G.point2 v) c₀ ≠ 0 ∧
    φ v ∘ e = embed2 (stateAt (MixedShimura2.co M) θ) c₀ (G.point2 v) ∧ (H v).det ≠ 0 ∧ (∀ p q, AnalyticAt ℂ (fun v => H v p q) v) ∧ FunctionalTranscendence.IsInvariantPoint v (H v)⁻¹ ∧
    (H v).toBlocks₁₂ = 0 ∧ (H v).toBlocks₂₁ = 0 ∧ (∀ z, ∃ s : FunctionalTranscendence.archimedeanSum G.interp → ℂ, z = ∑ k, s k • X k v) ∧ ∀ k, AnalyticAt ℂ (X k) v ∧
      (∀ o, fderiv ℂ (fun v => φ v o) v (X k v) = eval (φ v) (a k o)) ∧
      ∀ p q, fderiv ℂ (fun v => H v p q) v (X k v) = ((C k).map (eval (φ v)) * H v) p q
def EventualDomainAndChartBounds : Prop := ForAllBaseCoordinates fun _ r M _ _ B _ _ θ => ∀ V, Siegel2.F.Subvariety2 (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) V → ∃ 𝒰 : Set (B.L r), 𝒰.Finite ∧
  ∀ W, Siegel2.F.Optimal2 (B.X r) (coordForm (stateAt (MixedShimura2.co M) θ)) (uniformAuxiliaryCoordinateData M ⊥) V W → ∃ l ∈ 𝒰, ∃ x, TorsionMatrixCompatibility l x ∧
    IsLeast {Z | uniformAuxiliaryCoordinateData M ⊥ Z ∧ W ⊆ Z} (levelOrbit M (pairedLocus l x))
def ChartBoundsAssembly : Prop := G.zariskiLimit → frameTransportUnderBasisChange → SpecialSubvarietyAxioms → SpecialLocalParametrization → AnalyticCountableUnionCriterion → CoordinateComparisonAndActionGraphs → SliceSubvarietyAndDimension → FamilyCriterionAndCountableCover → ProductCorrespondenceClosedOverField → LocalChartFamilyExists → CurveTranscendenceBound → AnalyticVectorFieldData → EventualDomainAndChartBounds
def GeometryFromTransportAndInverse : Prop := frameTransportUnderBasisChange → SpecialSubvarietyAxioms → AnalyticCountableUnionCriterion → CoordinateComparisonAndActionGraphs → SliceSubvarietyAndDimension → FamilyCriterionAndCountableCover → EventualDomainAndChartBounds → OptimalFiniteness2

def UniformFiberHeightBound : Prop := MixedShimura2.consistentBlockSum fun g r M 𝔲 𝒟 => ∀ (μ : Type) [Fintype μ] (𝒢 : Finset (MvPolynomial (μ ⊕ Fin 𝒟.n) ℤ)),
  (∀ F ∈ 𝒢, ∃ k : ℕ, F.IsWeightedHomogeneous (Sum.elim (fun _ => 0) fun _ => 1) k) → ∃ C : ℝ,
  ∀ (k k₁ : ComplexSubfield) [NumberField k] [NumberField k₁] (a : μ → k) V,
    V = {p ∈ MixedShimura2.siegelBlockMatrices g r | ∀ F ∈ 𝒢, aeval (Sum.elim (fun i => (a i : ℂ)) (𝒟.θ p)) F = 0} → ∀ T ∈ V, ∀ y (t : ℝ),
    MixedShimura2.Special2.seq2 M ∈ k → (∀ i, coordinateRatio (𝒟.θ T) i ∈ k) → MixedShimura2.Special2.specializationData4 M T k₁ y → MixedShimura2.Special2.IsPlaneNorm M 𝔲 T → MixedShimura2.Special2.analyticCurvesStayInSpecial 𝔲 V T →
    LaurentPoly k (MixedShimura2.Special2.DiagonalTorsion M 𝔲 T) t → ht y ≤ C * (logRootDiscriminant2 k + t + Module.finrank ℚ k + ht a)
def ThetaHeightComparison : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) M, 0 < M → 3 ∣ M → ∃ (c : ℝ) (N : ℕ), 0 < N ∧ ∀ y ∈ D.X, ∀ (k : ComplexSubfield) [NumberField k]
  (η : Fin (C.r M) × Fin (C.r M) → k), C.ζ 3 ∈ k → C.ζ M ∈ k → (∀ i, (η i : ℂ) = coordinateRatio (C.θ M y) i) →
  (∃ ξ, ThetaCoordinatesOver C y k ξ ∧ ht η ≤ c * (ht ξ + 1)) ∧ ∀ y' ∈ D.X, ∀ O : ValuationSubring ℂ, O.valuation (N : ℂ) = 1 →
    isInertConjugate (coordinateRatio (C.θ M y)) (coordinateRatio (C.θ M y')) O → isInertConjugate (coordinateRatio (C.θ 3 y)) (coordinateRatio (C.θ 3 y')) O ∧
      (¬ H.errorSubspace C y O → y' ∈ orbitSet (D.level2 3) {y} → y' ∈ orbitSet (D.level2 M) {y})
def PolynomialBoundAssembly : Prop := MixedShimura2.Special2.UniformLevelExistenceCondition → MixedShimura2.Special2.BoundedLieHullStatement → UniformFiberHeightBound → RootDiscriminantBound → ThetaHeightComparison → frameTransportUnderBasisChange → SpecialSubvarietyAxioms → ProductModelCriterion → ProductModelAndOrbitCriterion → SliceSubvarietyAndDimension → FiberConditionOfNoLift → CountingImpliesPositiveDimensionalLift →
  ∀ S, SchemeConjugationCompatibility S → SchemeSpecializationData S → SmallOrValuationBound S → HeightBoundByDiscriminant S → InertConjugateAlternative S → torsionLevelFromThreeBounds S → PolynomialBoundOrSmallConjugate S
def DiscriminantEstimateAssembly : Prop := Z.AuxiliaryHeightSublinear → Z.ExistsAdaptedTranscendenceBasis → Z.uniformGeneralTypeBound → Z.GaloisActionOnDomainPoints → Z.thetaRigidity → RootDiscriminantBound → ∀ S, HeightBoundByDiscriminant S
def eligible {D : Datum2} (C : D.ThetaFamilyData) (y : Vec2 D.n ℝ) (v : SquareMatrix D.n ℤ) : Prop :=
  ∀ σ u, C.GaloisCompatibleData σ y y u → ∀ M, 0 < M → sameValueAt M (u M * v) (v * u M)
def DoubleBracketRelation (D : Datum2) (y : Vec2 D.n ℝ) (v w : SquareMatrix D.n ℤ) : Prop := ∃ (V : RationalSubspace D.n) (N : ℕ) (p : SquareMatrix D.n ℤ) (q : ℚ), D.IsMinimalLie V y ∧ D.IsCellProjection V N p ∧
  w.map (Int.cast : ℤ → ℚ) = q • ∑ i, ∑ j, (p.map (Int.cast : ℤ → ℚ) * (killingMatrix2 D.L ℚ)⁻¹) i j •
    ⁅ad D.L ℚ (Pi.single i 1), ⁅ad D.L ℚ (Pi.single j 1), v.map (Int.cast : ℤ → ℚ)⁆⁆
def CartanTransferAlongBracket : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) y v w, eligible C y v → DoubleBracketRelation D y v w → eligible C y w
def StabilizerSubspaceBound : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ U y N v (n : ℕ) (x : Fin n → SquareMatrix D.n ℤ) (B : ℝ), D.TorsionMatrixCompatibility U y → D.IsCellProjection U N v → 2 ≤ B →
  (∀ i, Siegel2.uniformHeightOrSubspace.Control B (x i)) → FinitenessEstimates.Stab (FinitenessEstimates.DomainSizeBound y y) (Set.range x) → ∃ V, D.IsMinimalLie V y ∧
    (∀ a ∈ D.pp y, a ∈ project2 V ↔ ∀ z : SquareMatrix D.n ℝ, (∀ i, Commute (FinitenessEstimates.toReal2 (x i)) z) → FinitenessEstimates.DomainSizeBound a a z = 0) ∧
    ((∀ a ∈ project2 V, FinitenessEstimates.DomainSizeBound a a (FinitenessEstimates.toReal2 v) = 0) ∨ ∃ (w : SquareMatrix D.n ℤ) (m : ℕ), DoubleBracketRelation D y v w ∧ 0 < m ∧ (m : ℝ) ≤ B ^ c ∧
      ∀ l : ℕ, l.Prime → (∀ i, Commute (H.gatherAt l (x i)) (H.gatherAt l w)) → l ∣ m)
end MixedShimura3
