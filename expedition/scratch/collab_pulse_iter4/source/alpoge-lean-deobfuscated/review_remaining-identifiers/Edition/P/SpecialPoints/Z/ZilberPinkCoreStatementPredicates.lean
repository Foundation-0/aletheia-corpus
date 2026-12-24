/- Reading edition
Defines the bounded-data predicates, theta pairing sets, kernel level and dimension
descent bounds, counting hypotheses, and structures that package the uniform inputs for
the core reduction.
-/

import P.SpecialPoints.A.AckermannGrowthAndDefinableCoordinates
import P.SpecialPoints.E.EffectiveZilberPinkFormulations
import P.PureShimura.T.TopLevelFrameAndLiftSpecifications
import P.PureShimura.G.GaloisConjugationAxiomsForThetaModels
import P.PureShimura.G.GaloisCorrespondenceAxiomsAndReductions
import P.AdditionalResults.E.EffectiveIrreducibleComponentBounds

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds2
open PureShimura2 PureShimura2.Datum2 Matrix MvPolynomial
open GrowthBounds (IsCutOutByHomogeneousEquations CoordDual)
open ZilberPink3 (CoordinateRelationDegreeBound)

def isBoundedDatum (D : Datum2) (R : ℕ) : Prop := ScaleAtLeast65536 R ∧ Small2 D.L R ∧ hasBoundedCoords ℝ R D.y₀
def ReducedFourVertexData {σ τ : Type} (R : ℕ) (α : Matrix σ τ ℚ) : Prop := ∀ i j, flagWeightsSatisfy R (α i j)
def CellAssignment {n : ℕ} (R : ℕ) (γ : IntGL n) : Prop := ∀ i j, |γ.1 i j| ≤ R ∧ |γ⁻¹.1 i j| ≤ R
def logT (M R : ℕ) : Prop := 0 < M ∧ 3 ∣ M ∧ M ≤ R
structure SymplecticGrowth (D D' : Datum2) (α : Matrix (Fin D'.n) (Fin D.n) ℚ) (z : Vec2 D'.n ℝ) : Prop where
  lie : ∀ x, α * ad D.L ℚ x = ad D'.L ℚ (α *ᵥ x) * α
  lieCenter : ad D'.L ℝ z * realMatrix α = 0 ∧ D'.shiftDerivation (D'.partner z) = ⊥
  mem : ∀ y ∈ D.X, realMatrix α *ᵥ y + z ∈ D'.X
def scaledThetaPairs {A κ κ' : Type} (X : Set A) (θ : A → κ → ℂ) (θ' : A → κ' → ℂ) (p : (κ → ℂ) × (κ' → ℂ)) : Prop :=
  ∃ y ∈ X, ∃ s s' : ℂ, s ≠ 0 ∧ s' ≠ 0 ∧ p = (s • θ y, s' • θ' y)
section
variable {D : Datum2} (C : D.ThetaFamilyData)
structure IsPlaneNorm (M b : ℕ) : Prop where
  r : C.r M ≤ b
  bs : ∃ k ≤ b, scaleFactor5.ExpansionTermIndex M k (C.θ M)
  one : ∀ T ∈ C.𝒯 M, T.card = 1
  ζ : flagWeightsSatisfy b (C.ζ M)
  sc : ‖C.θ M D.y₀‖ = 1
def kernelLevelBound (c : ℕ) : Prop := ∀ y k η, C.Support2 k y → C.HasIntegralHeightBound k y η → ∃ N, D.KernelTestBounds y N ∧ (N : ℝ) ≤ (Module.finrank ℚ k + η + 2) ^ c
def heightOrSubspaceAlt (c : ℕ) : Prop := ∀ y k N, C.Support2 k y → D.KernelTestBounds y N →
  C.HasIntegralHeightBound k y ((Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c) ∨ ∃ (U : RationalSubspace D.n) (X : ℕ), U ≠ ⊥ ∧
    D.IsMinimalLie U y ∧ U ≤ D.partner y ∧ D.PrimePowerOrbitLocalSpec U X ∧ (X : ℝ) ≤ (Module.finrank ℚ k * Real.log (3 * N) + 2) ^ c
def dimensionDescentStep (c : ℕ) : Prop := ∀ y k U X, C.Support2 k y → D.IsMinimalLie U y → U ≤ D.partner y → U ≠ ⊥ →
  D.PrimePowerOrbitLocalSpec U X → ∃ y₁ k₁, C.Support2 k₁ y₁ ∧ Module.finrank ℚ k₁ ≤ Module.finrank ℚ k * (X + 2) ^ c ∧
    Module.finrank ℚ (D.partner y₁) < Module.finrank ℚ (D.partner y) ∧ ∀ N₁, D.KernelTestBounds y₁ N₁ → ∃ N, D.KernelTestBounds y N ∧ N ≤ (X + N₁ + 2) ^ c
def polyTorsionLevelBound (b : ℕ) : Prop := ∀ d : ℕ, ∀ p ∈ D.X, Siegel2.F.BoundedAlgebraicDegree ⊥ d (C.θ 3 p) → ∃ N ≤ b * d ^ b, D.HasSpecialLevel (D.pointSpecialClosure p) N
variable (D)
def LevelFunction (b : ℕ) (y : Vec2 D.n ℝ) : Prop := ∃ P, CellAssignment b P ∧ D.IntegralChangeOfBasis P (1 / b) y
def fundamentalDomainReach (b : ℕ) : Prop := ∀ y ∈ D.X, ∃ γ ∈ D.level2 3, LevelFunction D b (act2 γ y)
def congruenceGeneration (M b : ℕ) : Prop := D.level2 M ≤ Subgroup.closure {γ ∈ D.level2 M | CellAssignment b γ} ∧
  ∀ γ ∈ D.level2 1, ∃ t, CellAssignment b t ∧ t ∈ D.level2 1 ∧ t⁻¹ * γ ∈ D.level2 M
def projectionEntryBound (a b : ℕ) : Prop := ∀ U y N v, LevelFunction D a y → D.TorsionMatrixCompatibility U y → D.IsCellProjection U N v → ∀ i j, |v i j| ≤ b * N ^ 2
def countingYieldsCurve {κ : Type} (θ : Vec2 D.n ℝ → κ → ℂ) (𝔉 : Vec2 D.n ℝ → Prop) (c : ℕ → ℕ → ℕ) : Prop := ∀ (δ e : ℕ) V, 0 < e →
  IsCutOutByHomogeneousEquations D.X θ Set.univ δ V → ∀ (T : ℝ) (S : Finset (Vec2 D.n ℝ)) (v : Vec2 D.n ℝ → SquareMatrix D.n ℤ), 1 ≤ T →
    (∀ p ∈ S, p ∈ V ∧ 𝔉 p ∧ D.PreservesPeriodFlag ((v p).map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v p i j : ℝ)| ≤ T) →
    c δ e * T ^ (1 / (e : ℝ)) < S.card → ∃ p ∈ S, ∃ p' ∈ S, ∃ (y : ℂ → Vec2 D.n ℝ) (w : ℂ → SquareMatrix D.n ℂ),
      D.LocalModelGrowth y ∧ Siegel2.IsHolomorphicAtIdentity (Siegel2.partitionEntropy w) ∧ y 0 = p ∧ w 0 = (v p').map (Int.cast : ℤ → ℂ) ∧ Siegel2.HasTranscendenceDegreeAtMost 1 (Siegel2.partitionEntropy w) ∧
        ∀ t ∈ Metric.ball (0 : ℂ) 1, y t ∈ V ∧ D.PreservesPeriodFlag (w t) (y t)
def UniformQuantitativeBounds {κ : Type} (θ : Vec2 D.n ℝ → κ → ℂ) (b : ℕ) (c : ℕ → ℕ → ℕ) : Prop := ∃ 𝔉, (∀ y ∈ D.X, ∃ γ ∈ D.level2 3, 𝔉 (act2 γ y)) ∧
  (∀ U y N v, 𝔉 y → D.TorsionMatrixCompatibility U y → D.IsCellProjection U N v → ∀ i j, |v i j| ≤ b * N ^ b) ∧ countingYieldsCurve D θ 𝔉 c
end

variable (F : ℕ → ℕ) (S : Scheme2)
structure ExplicitInequalities2 : Prop where
  nm : ∀ D M R, isBoundedDatum D R → logT M R → IsPlaneNorm (S.C D) M (F R)
  inducedMap : ∀ D D' α z M M' R, isBoundedDatum D R → isBoundedDatum D' R → logT M R → logT M' R → ReducedFourVertexData R α → hasBoundedCoords ℝ R z → SymplecticGrowth D D' α z →
    coeffBound2 (F R) (scaledThetaPairs D.X ((S.C D).θ M) fun y => (S.C D').θ M' (realMatrix α *ᵥ y + z))
def existsAdmissibleThetaChoice : Prop := ∃ S, ExplicitInequalities2 F S
def approxPoint : Prop := ∀ n (L : LieLattice2 n) R, ScaleAtLeast65536 R → Small2 L R → ∀ J ∈ periodPoints2 L, ∃ J' ∈ hermitianDomain2 L J, hasBoundedCoords ℝ (F R) J'
def AdaptedPolynomialBasis : Prop := ∀ D R, isBoundedDatum D R → fundamentalDomainReach D (F R) ∧ projectionEntryBound D R (F R) ∧ ∀ M, 0 < M → M ≤ R → congruenceGeneration D M (F R)
def uniformKernelLevelBound : Prop := ∀ D R, isBoundedDatum D R → kernelLevelBound (S.C D) (F R)
def uniformHeightOrSubspace : Prop := ∀ D R, isBoundedDatum D R → heightOrSubspaceAlt (S.C D) (F R)
def uniformDimensionDescent : Prop := ∀ D R, isBoundedDatum D R → dimensionDescentStep (S.C D) (F R)
def torsionLevelFromThreeBounds : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) b, ScaleAtLeast65536 b → D.n ≤ b → flagWeightsSatisfy b (C.ζ 3) → kernelLevelBound C b → heightOrSubspaceAlt C b → dimensionDescentStep C b → polyTorsionLevelBound C (A 1 b)
def countingSlotDegree (n b δ e : ℕ) : ℕ := slotDegree (n ^ 2 + 60) (δ + e + b)
def SmallPointGapAndCounting : Prop := ∀ D R, isBoundedDatum D R → UniformQuantitativeBounds D ((S.C D).θ 3) (F R) (countingSlotDegree D.n (F R))
def existsCountingInput : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData), ∃ b, UniformQuantitativeBounds D (C.θ 3) b (countingSlotDegree D.n b)
def existsMonotoneCountingInput : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData), ∃ b c, (∀ e, Monotone (c · e)) ∧ UniformQuantitativeBounds D (C.θ 3) b c

def optimalFamilyBounds (D : Datum2) {κ : Type} (θ : Vec2 D.n ℝ → κ → ℂ) (K : Set ℂ) (ω : ℝ) (V : Set (Vec2 D.n ℝ)) : Prop :=
  {W | Siegel2.F.Optimal2 D.X (Siegel2.F.coordForm θ) D.SpecialSet2 V W}.Finite ∧ ({W | Siegel2.F.Optimal2 D.X (Siegel2.F.coordForm θ) D.SpecialSet2 V W}.ncard : ℝ) ≤ ω ∧
    ∀ W, Siegel2.F.Optimal2 D.X (Siegel2.F.coordForm θ) D.SpecialSet2 V W → ∀ c : Fin (Siegel2.F.dim D.X (Siegel2.F.coordForm θ) W + 2) → κ, ∃ (e : ℕ) (P : MvPolynomial _ ℂ),
      (e : ℝ) ≤ ω ∧ P ≠ 0 ∧ CoordDual K e P ∧ ∀ y ∈ W, eval (θ y ∘ c) P = 0
def optimalBoundsFromCounting : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) b c, ScaleAtLeast65536 b → D.n ≤ b → C.r 3 ≤ b → flagWeightsSatisfy b (C.ζ 3) → polyTorsionLevelBound C b → UniformQuantitativeBounds D (C.θ 3) b c →
  ∀ δ d e K V, 0 < e → FinitelyGeneratedOfDegree2 d K → IsCutOutByHomogeneousEquations D.X (C.θ 3) K δ V →
    optimalFamilyBounds D (C.θ 3) K ((slotDegree 3 b * (c (δ + 1) (slotDegree 2 b * e) + 1)) ^ 8 * (d : ℝ) ^ (1 / (e : ℝ))) V ∧
    ∀ W, Siegel2.F.Optimal2 D.X (Siegel2.F.coordForm (C.θ 3)) D.SpecialSet2 V W → ∃ U y, D.IsAdmissibleExtension U y ∧ IsLeast {S | D.SpecialSet2 S ∧ W ⊆ S} (orbitSet (D.level2 3) (D.subspaceSlice U y)) ∧
      LinearGroup.SpannedByBounded U ((slotDegree 3 b * (c (δ + 1) (slotDegree 2 b) + 1) * d) ^ slotDegree 2 b)
structure isDefinedAtLevel {D : Datum2} (C : D.ThetaFamilyData) (M b : ℕ) : Prop where
  hundred_le_lam : ScaleAtLeast65536 b ∧ D.n ≤ b ∧ logT M b
  nm : IsPlaneNorm C 3 b ∧ IsPlaneNorm C M b
  inducedMap : ∀ γ ∈ D.level2 1, coeffBound2 b (scaledThetaPairs D.X (C.θ M) fun y => C.θ M (act2 γ y)) ∧ coeffBound2 b (scaledThetaPairs D.X (C.θ M) (C.θ 3))
  gen : congruenceGeneration D M b
  hcLe2 : polyTorsionLevelBound C b
def importedModelFromLevel : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) M b c, isDefinedAtLevel C M b → (∀ e, Monotone (c · e)) → UniformQuantitativeBounds D (C.θ 3) b c → ∀ J ∈ periodPoints2 D.L, D.y₀ ∈ hermitianDomain2 D.L J →
  ∃ (r : ℕ) (θ : Fin r → Frame2 D.L J → ℂ), ∃ ζ, ImportedModel D.L J θ M (A 30 b) ζ ∧
    UniformCoordinateBounds D.L J θ M ζ (fun δ e => slotDegree 9 (c (slotDegree 3 (δ + A 30 b)) (A 30 b * e) + δ + e + A 30 b)) (A 30 b)
def existsLevelData : Prop := ∀ (D : Datum2) M, 0 < M → 3 ∣ M → ∃ (C : D.ThetaFamilyData) (b : ℕ), isDefinedAtLevel C M b
def reductionToUniform : Prop := existsLevelData → importedModelFromLevel → (existsMonotoneCountingInput → Uniform3) ∧ (existsCountingInput → UniformPointCoordinateBounds)
structure withinBounds : Prop where
  inducedMap : MonotoneWithAckermannLowerBound F ∧ ∀ R, ScaleAtLeast65536 R → F R ≤ ack 10 R
  nm : ExplicitInequalities2 F S
  hyPos : approxPoint F
  red : AdaptedPolynomialBasis F
  ar : uniformKernelLevelBound F S ∧ uniformHeightOrSubspace F S ∧ uniformDimensionDescent F S
  left_independent_input_proof : SmallPointGapAndCounting F S
def uniformFromCore : Prop := torsionLevelFromThreeBounds → importedModelFromLevel → ∀ F S, withinBounds F S → CombinedExplicitBoundsForm

end PureShimuraBounds2
