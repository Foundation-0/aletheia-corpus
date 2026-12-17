/- Reading edition
Declares Prop interfaces bounding heights of power series coefficients and of defining
linear equations, controlling discriminants of generated number fields, and stating
implications that chain these height estimates together.
-/

import P.PureShimura.Z.ZilberPinkReductionStatementsPart3
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.SpecialPoints.B.BoundedGeneratorFieldDegreeStatement
import P.PureShimura.Q.QuantifiedStabilizerAndBoundaryBounds
import P.PureShimura.P.PadicExpansionStatementInterfaces
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence
open Matrix PureShimura2.LatticeModel Filter Topology
open Transfer4 (RulePiece logT)
open W (IsBoundedAlgebraic)
def adKernelInvariantStmt : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 16)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ∀ (P : CoordinateFamily e) b γ η j (t : Vec2 D.n ℤ), ExpansionTermIndex P b γ → weightAt P γ η j → LinearGroup.IsKilledByAd D P.y (matrixCentralizer t) →
  η *ᵥ alpha_coroot p (matrixCentralizer t) = alpha_coroot p (matrixCentralizer t) → ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔
    ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ e.C j *ᵥ a = 0
def thetaQuotientExpansionStmt : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 15)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {_ C p _} e _ => ∀ (P : CoordinateFamily e) h, HasCompatibleGaloisLift P h → ∃ (i : _) (G : Fin (C.r 3) → MvPowerSeries (Fin e.s.m) e.w.V),
  Function.Injective (of fun a k => (MvPowerSeries.coeff (Finsupp.single k 1) (G a)).1).mulVec ∧
  ∀ (ev : MvPowerSeries (Fin e.s.m) e.w.V →ₐ[e.w.V] e.w.V) Q y E,
    SlotIndex P h (∑ k, ((p : ℂ) * (ev (.X k)).1) • Pi.single (e.s.low k).1 1) Q → HasLocalFactorNetwork 3 1 Q y E →
      C.θ 3 y i ≠ 0 ∧ ∀ a, Siegel2.F.embed2 (C.θ 3) i y a = (ev (G a)).1
def compatibleWeightPowerStmt : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 17)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e _ => ∀ U t Λ (P : CoordinateFamily e) b γ η j, GeneralPosition2 D U t P.y → genericFiberImageIsWeightSpace U t Λ P → ExpansionTermIndex P b γ → weightAt P γ η j →
  η *ᵥ alpha_coroot p (matrixCentralizer t) = alpha_coroot p (matrixCentralizer t) → (∀ a ∈ U, η *ᵥ alpha_coroot p a ∈ Submodule.span (HasBoundedProjectiveCoords p) (alpha_coroot p '' (U : Set (Vec2 D.n ℚ)))) →
  ∃ n : ℕ, 0 < n ∧ ∀ a, e.C j ^ n *ᵥ a ∈ perm2 e.toTaggedSlotIndex Λ → compatLocus e.toTaggedSlotIndex Λ a
def compatibleWeightImplication : Prop := GroupStructureAndHeckeTori → ExpansionTermSymmetries → FormalNeighborRelationAxioms → GaugeNormalFormUnique → FrameRigidityStatement → ChartFillsSpecialLocus → ThetaCoordinateCompatibility → PadicEvaluationProperties → wittFamilyParametrizationStmt → curveExpansionStmt → thetaQuotientExpansionStmt → AlgebraicLipschitzFamilyCoincidence → ZariskiDenseSupportTransfer → compatibleWeightPowerStmt
def torsionStabilizerStmt : Prop := forAllLargePrimesLoc (degree18 := (PureShimuraBounds2.Y.affineLineGrading 3)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun e _ => ∀ Λ b j ϱ (n : ℕ), 0 < n → (∃ k ∈ FiniteGrowthAlgebra.G e.H ⊤ e.W.toSubring, b = k * e.H.scale2 e.μ e.ϖ) → e.DiagonalTorsion ⊤ ϱ →
  e.isFixedTorusConjugate ϱ b → e.isFixedTorusConjugate ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) → (∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1) →
  (∀ a, e.C j ^ n *ᵥ a ∈ perm2 e.toTaggedSlotIndex Λ → a ∈ perm2 e.toTaggedSlotIndex Λ) →
  (∃ k ∈ FiniteGrowthAlgebra.G e.H Λ e.W.toSubring, b = k * e.H.scale2 e.μ e.ϖ) ∧ ∃ rhoPrime, e.DiagonalTorsion Λ rhoPrime ∧ ∀ g, e.isFixedTorusConjugate ϱ g → e.isFixedTorusConjugate rhoPrime g
def stabilizerImplication : Prop := FiniteGrowthAlgebra.chevalleyRelationsStatement → wittFamilyParametrizationStmt → WeightSupportKernelCharacterization → adKernelInvariantStmt → compatibleWeightPowerStmt → torsionStabilizerStmt → BaseRationalAndFrameRefined
def algebraicSeriesHeightStmt : Prop := ∀ d J : ℕ, PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition d).conj2 (PureShimuraBounds2.Y.Condition J)) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun (c : ℕ) => ∀ (X : ℝ) (τ : Fin d → ℂ) (φ : MvPowerSeries (Fin d) ℂ) (P : MvPolynomial (Option (Fin d)) ℂ),
  2 ≤ X → P ≠ 0 → (P.totalDegree : ℝ) ≤ X → (∀ μ, IsBoundedAlgebraic X (P.coeff μ)) → (∀ i, HasBoundedDenominator2 X (τ i)) →
  MvPolynomial.aeval (fun o : Option _ => o.elim φ fun i => .C (τ i) + .X i) P = 0 →
  ∀ ν : _ →₀ ℕ, ν.degree ≤ J → HasBoundedDenominator2 (X ^ c) (φ.coeff ν)
def frameSeriesHeightStmt : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) (s : TaggedSlotIndex) K N (g : normProduct.GlobalChartModel C s.s K N) (d J : ℕ), FiniteDimensional ℚ K → PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.Y.Condition C).conj2 ((PureShimuraBounds2.Y.Condition s).conj2 ((PureShimuraBounds2.Y.Condition g).conj2 ((PureShimuraBounds2.Y.Condition d).conj2 (PureShimuraBounds2.Y.Condition J))))) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun (c : ℕ) =>
  ∀ (X : ℝ) (x : g.R →+* ℂ) (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : Vec2 s.s.N (MvPowerSeries (Fin d) ℂ)), 2 ≤ X →
    (∀ a, x (g.o a) = (a : K)) → Formula (d := d) s g x ψ W →
    (∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → HasBoundedDenominator2 X ((ψ (g.f j)).coeff ν)) → ∀ i (ν : _ →₀ ℕ), ν.degree ≤ J → HasBoundedDenominator2 (X ^ c) ((W i).coeff ν)
def definingEquationHeightStmt : Prop := ∀ s : TaggedSlotIndex, (∀ a : Vec2 s.s.N ℂ, (∀ Z, ActiveKeysBounded s.H s.μ ⊤ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (ex s.H Z *ᵥ a) i = 0) → a = 0) →
  PureShimuraBounds2.Y.ExponentVector (PureShimuraBounds2.Y.Condition s) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun (c : ℕ) => ∀ (X : ℝ) Λ (q : SquareMatrix s.s.N ℂ) (W Z : Vec2 s.s.N (MvPowerSeries (Fin (negOneWeightCard s Λ)) ℂ)), 2 ≤ X → Lie.isAutomorphismMatrix s.H.L q → ActiveKeysBounded s.H s.μ ⊤ W →
    ActiveKeysBounded s.H s.μ Λ Z → (∀ i, (W i).constantCoeff = 0 ∧ (Z i).constantCoeff = 0) →
    Function.Injective (of fun a k => MvPowerSeries.coeff (Finsupp.single k 1) (Z a)).mulVec →
    isWeightTriangular s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → HasBoundedDenominator2 X ((W i).coeff ν)) →
    (∃ L : SquareMatrix s.s.N ℂ, (∀ i j, HasBoundedDenominator2 (X ^ c) (L i j)) ∧ ∀ a, compatLocus s Λ (q *ᵥ a) ↔ L *ᵥ a = 0) ∧
      (Λ = ⊤ → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → HasBoundedDenominator2 X ((Z i).coeff ν)) → ∀ i j, HasBoundedDenominator2 (X ^ c) (q i j))
def linearEquationsHeightStmt (S : Scheme2) : Prop := ∀ D (g : DominatesLogIterates D (S.C D)), Top.IsVariableOrZero D → SubdataAndModularForms.hasBoundedRepresentationData D → PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.QuantitativeReduction.paddedTensor S D).conj2 ((PureShimuraBounds2.Y.Condition D).conj2 (PureShimuraBounds2.Y.Condition g))) (PureShimuraBounds2.Y.affineLineGrading 3) PureShimuraBounds2.Y.Condition fun (c : ℕ) => ∀ a ∈ g.𝒢, ∀ x y E k η U t (B : ℕ), a.On2 x y E →
  (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η → GeneralPosition2 D U t y → D.PrimePowerOrbitLocalSpec U B → (∀ i, |t i| ≤ B) → ∃ L : Fin 2 → SquareMatrix g.s.N ℂ,
    (∀ l i j, HasBoundedDenominator2 ((Module.finrank ℚ k + η + B + 2) ^ c) (L l i j)) ∧ ∀ z, z ∈ E.mulVec '' compatibleVectors D U t y ↔ ∀ l, L l *ᵥ z = 0
def linearEquationsImplication : Prop := ∀ S, GeometricPointStabilizers.SmallBoundaryBoundQuantified S → GeometricPointStabilizers.RestrictedStabilizerBoundQuantified → ThetaBoundForTorusVectors → FrameRigidityStatement → ChartFillsSpecialLocus → AdaptedChartExistence → WeightSupportKernelCharacterization → algebraicSeriesHeightStmt → ConjugatePairSeriesRelation → frameSeriesHeightStmt → definingEquationHeightStmt → linearEquationsHeightStmt S
def rationalGeneratorsStmt : Prop := ∀ s : TaggedSlotIndex, PureShimuraBounds2.Y.ExponentVector (PureShimuraBounds2.Y.Condition s) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun (c : ℕ) => PureShimuraBounds2.Y.ExponentVector (PureShimuraBounds2.Y.Condition s) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun (r : ℕ) => ∀ (k : H.ComplexSubfield) (X : ℝ) (L : Fin 2 → SquareMatrix s.s.N ℂ) Λ, ∀ q ∈ FiniteGrowthAlgebra.G s.H ⊤ (⊤ : Subring ℂ), FiniteDimensional ℚ k →
  2 ≤ X → (∀ l i j, HasBoundedDenominator2 X (L l i j)) → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ z, (∀ l, L l *ᵥ z = 0) → ∀ l, L l *ᵥ (σ ∘ z) = 0) →
  isWeightTriangular s.H s.μ q → (∀ z, q *ᵥ z ∈ perm2 s Λ ↔ ∀ l, L l *ᵥ z = 0) → ∃ (k' : H.ComplexSubfield) (b : Fin r → ℂ), k ≤ k' ∧ FiniteDimensional ℚ k' ∧
    Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ (∀ i, b i ∈ k' ∧ HasBoundedDenominator2 ((Module.finrank ℚ k + X) ^ c) (b i)) ∧
    ∃ q' ∈ FiniteGrowthAlgebra.G s.H ⊤ (Subring.closure (Set.range b)), isWeightTriangular s.H s.μ q' ∧ ∀ z, q' *ᵥ z ∈ perm2 s Λ ↔ ∀ l, L l *ᵥ z = 0
def numberFieldReductionStmt : Prop := ∀ n : ℕ, PureShimuraBounds2.Y.ExponentVector (PureShimuraBounds2.Y.Condition n) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun (c : ℕ) => ∀ (k : H.ComplexSubfield) (X : ℝ) (b : Fin n → ℂ), FiniteDimensional ℚ k → 2 ≤ X → (∀ i, b i ∈ k ∧ HasBoundedDenominator2 X (b i)) →
  ∃ (r : ℕ) (_ : NumberField (IntermediateField.adjoin ℚ (Set.range b))), 0 < r ∧ Real.log r ≤ (Module.finrank ℚ k + X) ^ c ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr (IntermediateField.adjoin ℚ (Set.range b)) → q ∣ r) ∧
    ∀ p (v : RulePiece p), ¬ p ∣ r → (∀ i, v.ν (b i) ≤ 1) ∧ ((∀ i, v.σ (b i) = b i) →
      ∀ a ∈ IntermediateField.adjoin ℚ (Set.range b), ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε)
def finalAssemblyImplication : Prop := ∀ S, PureShimuraBounds2.QuantitativeReduction.boundedGeneratorFieldStatement → FiniteGrowthAlgebra.chevalleyRelationsStatement → boundedFiberWitnesses → LiftAdmissibleAndUnique → FrobeniusStructureUnique → LatticeModel.IsogenyRelationAxioms → FormalNeighborRelationAxioms → FrobeniusTransportCompatible → RankEmbeddingsFromSampling → AdaptedChartExistence → GaloisStableSpecialFiber S → linearEquationsHeightStmt S → rationalGeneratorsStmt → numberFieldReductionStmt → ExtensionNormalisesBasepoint S
end PureShimura2.TangentSymplecticCorrespondence
