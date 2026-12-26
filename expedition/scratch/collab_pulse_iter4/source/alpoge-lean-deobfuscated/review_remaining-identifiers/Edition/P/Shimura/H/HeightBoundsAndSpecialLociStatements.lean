/- Reading edition
States height bounds for theta coordinates via root discriminants and valuation
alternatives, defines the expansion context with its special loci and orbit closures, and
chains these hypotheses toward the final conclusion.
-/

import P.Shimura.M.MixedPeriodDomainsAndIndexedForms
import P.PureShimura.G.GaloisCorrespondenceAxiomsAndReductions
import P.PureShimura.H.HeightBoundsForAnalyticFamilies
import P.MixedShimura.P.PlaceCountsAndSpecialHeights

set_option autoImplicit false
noncomputable section
namespace MixedShimura3
open Matrix Complex PureShimura2 Filter
open Siegel2 (CoordinateFamily EventuallyOnPositiveMultiples NonzeroScalarProportional HasTranscendenceDegreeAtMost partitionEntropy)
open MixedShimura2.Special2 (ComplexSubfield coordinateRatio ht logRootDiscriminant2 LaurentPoly isInertConjugate hasSmallSubSpecial)
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

def ThetaCoordinatesOver {D : Datum2} (C : D.ThetaFamilyData) (y : Vec2 D.n ℝ) (k : ComplexSubfield) (ξ : Fin (C.r 3) × Fin (C.r 3) → k) : Prop :=
  C.Support2 k y ∧ ∀ i, (ξ i : ℂ) = coordinateRatio (C.θ 3 y) i
def SmallOrValuationBound (S : Scheme2) : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ y y' (k : ComplexSubfield) [NumberField k] ξ, ThetaCoordinatesOver (S.C D) y k ξ →
  (S.C D).Support2 k y' → H.Small2 D y (A ^ c) ∨ LaurentPoly k (fun O => H.errorSubspace (S.C D) y O ∨
    (isInertConjugate (coordinateRatio ((S.C D).θ 3 y)) (coordinateRatio ((S.C D).θ 3 y')) O ∧ y' ∉ orbitSet (D.level2 3) {y})) (ht ξ / A + A ^ c)
def HeightBoundByDiscriminant (S : Scheme2) : Prop := ∀ D : Datum2, ∃ c : ℝ, ∀ y (k : ComplexSubfield) [NumberField k] ξ (t : ℝ), ThetaCoordinatesOver (S.C D) y k ξ →
  LaurentPoly k (H.errorSubspace (S.C D) y) t → ht ξ ≤ c * (logRootDiscriminant2 k + t + (Module.finrank ℚ k : ℝ) ^ 2)
def RootDiscriminantBound : Prop := ∃ c : ℝ, ∀ (K k : ComplexSubfield) [NumberField K] [NumberField k] (κ : Type) [Fintype κ] (ξ : κ → ℂ)
  (T : Finset (κ → ℂ)) (lam : (κ → ℂ) → ℝ), k = K ⊔ IntermediateField.adjoin ℚ (Set.range ξ) → ↑T = MixedShimura2.Special2.HasBoundedDuplicationModel K ξ \ {ξ} →
  (∀ baseHom2 ∈ T, ∀ (k' : ComplexSubfield) [NumberField k'], k ≤ k' → (∀ i, baseHom2 i ∈ k') → LaurentPoly k' (isInertConjugate ξ baseHom2) (lam baseHom2)) →
    logRootDiscriminant2 k ≤ logRootDiscriminant2 K + c * (Module.finrank ℚ k : ℝ) ^ 2 + ∑ baseHom2 ∈ T, lam baseHom2
def levelPowerOperator (D : Datum2) (X : ℝ) (y y' : Vec2 D.n ℝ) : Prop :=
  ∃ (U : RationalSubspace D.n) (N : ℕ), D.IsMinimalLie U y ∧ U ≤ D.partner y ∧ D.PrimePowerOrbitLocalSpec U N ∧ (N : ℝ) ≤ X ∧ y' ∈ orbitSet (D.level2 3) (D.subspaceSlice U y)
def InertConjugateAlternative (S : Scheme2) : Prop := ∀ D : Datum2, ∃ c : ℕ, ∀ A : ℝ, 2 ≤ A → ∀ y y' (k₀ k : ComplexSubfield) [NumberField k₀] [NumberField k],
  (S.C D).Support2 k₀ y → k₀ ≤ k → (S.C D).Support2 k y' → levelPowerOperator D (A ^ c) y y' ∨
    LaurentPoly k (isInertConjugate (coordinateRatio ((S.C D).θ 3 y)) (coordinateRatio ((S.C D).θ 3 y'))) (logRootDiscriminant2 k₀ / A + (A + Module.finrank ℚ k) ^ c)
def FieldExtensionHeightStep : Prop := AdaptedPolynomialBasis → QuadraticProjectionBound → GaloisTransportOfLieDomains → LinearGroup.FrobeniusNorm → LinearGroup.K → LinearGroup.DominatingRationalVectorExists → LinearGroup.HeightSizeComparisons → LinearGroup.hMulLe17 → LinearGroup.hBetaLe5 → LinearGroup.ValuationMatrixBounds → LinearGroup.StepDescentProperty → LinearGroup.BlockStatementFamily → LinearGroup.SelfCorrespondencePreservesLeafSpace →
  RootDiscriminantBound → ∀ S, SmallOrValuationBound S → HeightBoundByDiscriminant S → InertConjugateAlternative S

structure MixedDatum (g : ℕ) where
  (D IsDirectSumDecomposition E : Datum2)
  ρ : Vec2 IsDirectSumDecomposition.n ℚ →ₗ[ℚ] Siegel2.MatrixFamily g ℚ
  π : CoordinateFamily g → Vec2 IsDirectSumDecomposition.n ℝ
  e : Fin IsDirectSumDecomposition.n ⊕ Fin D.n ≃ Fin E.n
  sum_single_mul_eq : LinearGroup.IsSiegelModel IsDirectSumDecomposition ρ π
  levelPowerOperator_prod : LinearGroup.IsProductDatum e
namespace MixedDatum
variable {g r M : ℕ} {𝔲 : MixedShimura2.Sub r} (B : MixedDatum g)
abbrev P (r : ℕ) := CoordinateFamily (g + r) × Vec2 B.D.n ℝ
def X (r : ℕ) : Set (B.P r) := MixedShimura2.siegelBlockMatrices g r ×ˢ B.D.X
def flipFirstBlock (x : B.P r) : Vec2 B.E.n ℝ := LinearGroup.prob B.e (B.π (MixedShimura2.tau2 x.1)) x.2
abbrev L (r : ℕ) := Siegel2.Lie (g + r) × RationalSubspace B.E.n
variable {B}
def pairedLocus (l : B.L r) (x : B.P r) : Set (B.P r) := {z | z.1 ∈ MixedShimura2.lieLocus l.1 x.1 ∧ B.flipFirstBlock z ∈ B.E.subspaceSlice l.2 (B.flipFirstBlock x)}
def TorsionMatrixCompatibility (l : B.L r) (x : B.P r) : Prop := MixedShimura2.TorsionMatrixCompatibility l.1 x.1 ∧ B.E.TorsionMatrixCompatibility l.2 (B.flipFirstBlock x)
def IsAdmissibleExtension (l : B.L r) (x : B.P r) : Prop := MixedShimura2.IsAdmissibleExtension l.1 x.1 ∧ B.E.IsAdmissibleExtension l.2 (B.flipFirstBlock x)
def SizeAtMost2 (l : B.L r) (N : ℕ) : Prop := MixedShimura2.SizeAtMost2 l.1 N ∧ ∃ N' ≤ N, B.E.PrimePowerOrbitLocalSpec l.2 N'
def hFinMod (l : B.L r) (x : B.P r) : ℕ := MixedShimura2.hFinMod (l.1 ⊓ LieSubalgebra.lieSpan ℚ _ {A | MixedShimura2.IsParabolicInfinitesimal A ∧ MixedShimura2.castBlock A = 0}) x.1 +
  B.E.hFinMod (l.2 ⊓ Submodule.span ℚ {a | ∃ A ∈ l.1, MixedShimura2.castBlock A = B.ρ fun i => a (B.e (.inl i))}) (B.flipFirstBlock x)
def specialHull (𝔲 : MixedShimura2.Sub r) (x : B.P r) : B.L r := (MixedShimura2.specialHull 𝔲 x.1, B.E.partner (B.flipFirstBlock x))
def levelOrbit (M : ℕ) (W : Set (B.P r)) : Set (B.P r) :=
  {z | ∃ γ ∈ MixedShimura2.degree_closure_realization g r M, ∃ δ ∈ B.D.level2 M, ∃ x ∈ W, z = (Siegel2.act2 γ.1 x.1, act2 δ x.2)}
def stateAt {κ κ' : Type} (θ : CoordinateFamily (g + r) → κ → ℂ) (θ' : Vec2 B.D.n ℝ → κ' → ℂ) (x : B.P r) (i : κ × κ') : ℂ := θ x.1 i.1 * θ' x.2 i.2
def SpecialSet2 (M : ℕ) (𝔲 : MixedShimura2.Sub r) (S : Set (B.P r)) : Prop := ∃ l x, IsAdmissibleExtension l x ∧ MixedShimura2.modular_uniform_below_budget g 𝔲 ≤ l.1 ∧ S = levelOrbit M (pairedLocus l x)
def uniformAuxiliaryCoordinateData (M : ℕ) (𝔲 : MixedShimura2.Sub r) (S : Set (B.P r)) : Prop := ∃ l x, TorsionMatrixCompatibility l x ∧ MixedShimura2.modular_uniform_below_budget g 𝔲 ≤ l.1 ∧ S = levelOrbit M (pairedLocus l x)
def toFamily2 (M : ℕ) (𝔲 : MixedShimura2.Sub r) (x : B.P r) : Set (B.P r) := levelOrbit M (pairedLocus (specialHull 𝔲 x) x)
def KernelTestBounds (M : ℕ) (S : Set (B.P r)) (N : ℕ) : Prop := ∃ l x, IsAdmissibleExtension l x ∧ SizeAtMost2 l N ∧ S = levelOrbit M (pairedLocus l x)
def LocalModelGrowth (x : ℂ → B.P r) : Prop := MixedShimura2.IsAdmissibleDisc2 (fun t => (x t).1) ∧ Siegel2.IsHolomorphicAtIdentity (fun t => B.D.co B.D.y₀ (x t).2) ∧
  (∀ t ∈ Metric.ball (0 : ℂ) 1, (x t).2 ∈ B.D.X) ∧ ∃ t ∈ Metric.ball (0 : ℂ) 1, x t ≠ x 0
end MixedDatum
open MixedDatum
def ForAllProductCoordinates (Q : ∀ (g r _M : ℕ) (_ : MixedShimura2.Sub r) (B : MixedDatum g) (κ : Type) [Fintype κ], (B.P r → κ → ℂ) → Prop) : Prop :=
  MixedShimura2.consistentBlockSum fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ (B : MixedDatum g) (κ : Type) [Fintype κ] (θ : Vec2 B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 →
    Q g r M 𝔲 B _ (stateAt 𝒟.θ θ)
def ForAllSchemeCoordinates (S : Scheme2) (Q : ∀ (g r _M : ℕ) (_ : MixedShimura2.Sub r) (B : MixedDatum g) (κ : Type) [Fintype κ], (B.P r → κ → ℂ) → Prop) : Prop :=
  MixedShimura2.consistentBlockSum fun g r M 𝔲 𝒟 => 3 ∣ M → ∀ B : MixedDatum g, Q g r M 𝔲 B _ (stateAt 𝒟.θ ((S.C B.D).θ M))
def ProductModelAndOrbitCriterion : Prop := ForAllProductCoordinates fun _ r M 𝔲 B _ _ θ => (∃ 𝒯, Siegel2.F.ImportedModel (B.X r) θ 𝒯) ∧
  ∀ x ∈ B.X r, ∀ z ∈ B.X r, NonzeroScalarProportional (θ x) (θ z) ↔ z ∈ levelOrbit M (pairedLocus (MixedShimura2.modular_uniform_below_budget _ 𝔲, ⊥) x)
def SliceSubvarietyAndDimension : Prop := ForAllProductCoordinates fun g r M 𝔲 B _ _ θ => ∀ l x, TorsionMatrixCompatibility l x → MixedShimura2.modular_uniform_below_budget g 𝔲 ≤ l.1 →
  Siegel2.F.Subvariety2 (B.X r) (Siegel2.F.coordForm θ) (levelOrbit M (pairedLocus l x)) ∧
    Siegel2.F.dim (B.X r) (Siegel2.F.coordForm θ) (levelOrbit M (pairedLocus l x)) + Module.finrank ℚ 𝔲 = hFinMod l x
def CurveTranscendenceBound : Prop := ∀ g, EventuallyOnPositiveMultiples fun M => 3 ∣ M → ∀ r (B : MixedDatum g) (κ : Type) [Fintype κ] (θ : Vec2 B.D.n ℝ → κ → ℂ) 𝒯, B.D.Base M θ 𝒯 →
  ∀ (x : ℂ → B.P r) c₀, LocalModelGrowth x → (∀ t ∈ Metric.ball (0 : ℂ) 1, stateAt (MixedShimura2.co M) θ (x t) c₀ ≠ 0) →
  ∃ l, TorsionMatrixCompatibility l (x 0) ∧ (∀ t ∈ Metric.ball (0 : ℂ) 1, x t ∈ pairedLocus l (x 0)) ∧ ∀ a b,
    HasTranscendenceDegreeAtMost a (fun t => Sum.elim (partitionEntropy (fun t => (x t).1) t) (B.D.co B.D.y₀ (x t).2)) →
    HasTranscendenceDegreeAtMost b (fun t => Siegel2.F.embed2 (stateAt (MixedShimura2.co M) θ) c₀ (x t)) → hFinMod l (x 0) + 1 ≤ a + b
def OptimalFiniteness2 : Prop := ForAllProductCoordinates fun g r M 𝔲 B _ _ θ => ∀ V, Siegel2.F.Subvariety2 (B.X r) (Siegel2.F.coordForm θ) V → ∃ 𝒰 : Set (B.L r), 𝒰.Finite ∧
  ∀ W, Siegel2.F.Optimal2 (B.X r) (Siegel2.F.coordForm θ) (uniformAuxiliaryCoordinateData M 𝔲) V W → ∃ l ∈ 𝒰, ∃ x, TorsionMatrixCompatibility l x ∧ MixedShimura2.modular_uniform_below_budget g 𝔲 ≤ l.1 ∧
    IsLeast {Z | uniformAuxiliaryCoordinateData M 𝔲 Z ∧ W ⊆ Z} (levelOrbit M (pairedLocus l x))
def CountingImpliesPositiveDimensionalLift : Prop := ForAllProductCoordinates fun _ r M 𝔲 B _ _ θ => ∀ V (ε : ℝ), Siegel2.F.Closed2 (B.X r) (Siegel2.F.coordForm θ) V → 0 < ε → ∃ C : ℝ,
  ∀ s ∈ B.X r, ∀ (k : ℕ) (N : ℝ) (F : Finset (B.P r)), 1 ≤ N →
    (∀ p ∈ F, p ∈ V ∧ Siegel2.F.dim (B.X r) (Siegel2.F.coordForm θ) (toFamily2 M 𝔲 p) = k ∧ MixedShimura2.Special2.smallAdmissibleCorrespondence 𝔲 N s.1 p.1 ∧ levelPowerOperator B.E N (B.flipFirstBlock p) (B.flipFirstBlock s)) →
    (∀ p ∈ F, ∀ q ∈ F, NonzeroScalarProportional (θ p) (θ q) → p = q) → C * N ^ ε < F.card → ∃ p ∈ F, Siegel2.F.IsOptimalAt (B.X r) θ (toFamily2 M 𝔲) V p
def ProductFamilyBoundCriterion : Prop := ForAllProductCoordinates fun _ r M 𝔲 B _ _ θ => Siegel2.F.largeCountForcesFamily (B.X r) θ (toFamily2 M 𝔲) (KernelTestBounds M)
def SchemeSpecializationData (S : Scheme2) : Prop := ForAllSchemeCoordinates S fun _ r M 𝔲 B _ _ θ => ∃ ζ, IsAlgebraic ℚ ζ ∧ Siegel2.F.Spec (B.X r) θ (SpecialSet2 M 𝔲) (toFamily2 M 𝔲) (KernelTestBounds M) ζ
def PolynomialBoundOrSmallConjugate (S : Scheme2) : Prop := ForAllSchemeCoordinates S fun _ r M 𝔲 B _ _ θ => ∀ (K : Subfield ℂ) V, FiniteDimensional ℚ K →
  Siegel2.F.Closed2 (B.X r) (Siegel2.F.formsOver θ K) V → ∃ c k : ℕ, ∀ d, ∀ p ∈ V, Siegel2.F.BoundedAlgebraicDegree K d (θ p) →
    ¬ Siegel2.F.IsOptimalAt (B.X r) θ (toFamily2 M 𝔲) V p → KernelTestBounds M (toFamily2 M 𝔲 p) (c * d ^ k) ∨ ∃ (σ : ℂ ≃+* ℂ) (p' : B.P r), (∀ a ∈ K, σ a = a) ∧
      Siegel2.F.GaloisRelated (B.X r) θ σ p p' ∧ (hasSmallSubSpecial 𝔲 c p'.1 ∨ H.Small2 B.D p'.2 c)
def SpecialSetConclusion (S : Scheme2) : Prop := ForAllSchemeCoordinates S fun _ r M 𝔲 B _ _ θ => Siegel2.F.OptFinite2 (B.X r) (Siegel2.F.coordForm θ) (SpecialSet2 M 𝔲)
def SpecialConclusionAssembly : Prop := ProductModelAndOrbitCriterion → SliceSubvarietyAndDimension → OptimalFiniteness2 → ProductFamilyBoundCriterion → ∀ S, SchemeSpecializationData S → PolynomialBoundOrSmallConjugate S → SpecialSetConclusion S
def ConclusionFromSpecialSet : Prop := ProductModelAndOrbitCriterion → SliceSubvarietyAndDimension → (∃ S, SpecialSetConclusion S) → ZilberPink2
def ConclusionFromUniformKernel : Prop := (∃ S, uniformKernelLevelBound S) → ZilberPink2
end MixedShimura3
