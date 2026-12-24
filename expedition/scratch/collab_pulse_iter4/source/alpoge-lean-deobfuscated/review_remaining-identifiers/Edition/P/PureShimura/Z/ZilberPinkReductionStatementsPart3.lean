/- Reading edition
Packages the intermediate propositions of the argument, including weight-support
conditions, Galois stability of special fibres, height bounds for power-series
coefficients and bounded-height solutions, and implications chaining them into the main
statements.
-/

import P.PureShimura.P.PAdicHeckeOrbitStatements
import P.PureShimura.H.HeckeStabilizerDegreeBoundStatements

set_option autoImplicit false
noncomputable section
namespace PureShimura2.TangentSymplecticCorrespondence
open Matrix PureShimura2.LatticeModel Filter Topology
open Transfer4 (RulePiece logT)
open W (IsBoundedAlgebraic)

def compatLocus (s : TaggedSlotIndex) (Λ : FiniteGrowthAlgebra.AuxVar2 s.l) (a : Vec2 s.s.N ℂ) : Prop := ∀ Z, ActiveKeysBounded s.H s.μ Λ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 →
  (ex s.H (-Z) *ᵥ a) i ≠ 0 → s.H.wt i ∈ Λ
def AdaptedChartExistence : Prop := ForAllSystems fun D s E y => ∀ U t, GeneralPosition2 D U t y → ∃ q ∈ FiniteGrowthAlgebra.G s.H ⊤ ⊤, isWeightTriangular s.H s.μ q ∧ ∃ Λ, IsAdaptedChartData s U t y Λ (q * E)
def WeightSupportKernelCharacterization : Prop := ∀ (D : Datum2) s U t y Λ (E : Frame2 s D), IsAdaptedChartData s U t y Λ E → ∀ a, a ∈ perm2 s Λ ↔
  ad s.H.L ℂ (E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ∧ compatLocus s Λ a
def ZariskiDenseSupportTransfer : Prop := ∀ (s : TaggedSlotIndex) Λ q (T : Set (Vec2 s.s.N ℂ)), Lie.isAutomorphismMatrix s.H.L q → (∀ Z ∈ T, ActiveKeysBounded s.H s.μ Λ Z ∧ ∃ Z', ActiveKeysBounded s.H s.μ Λ Z' ∧
    isWeightTriangular s.H s.μ (ex s.H (-Z') * q * ex s.H Z)) → (∀ P : MvPolynomial _ ℂ, (∀ Z ∈ T, MvPolynomial.eval Z P = 0) →
    ∀ Z, ActiveKeysBounded s.H s.μ Λ Z → MvPolynomial.eval Z P = 0) → ∀ a, q *ᵥ a ∈ perm2 s Λ → compatLocus s Λ a

def CoprimeTorsionKernelCriterion : Prop := ∀ (D : Datum2) (p : ℕ), p.Prime → ∀ y ∈ D.X, ∀ t : Vec2 D.n ℤ, LinearGroup.IsKilledByAd D y (matrixCentralizer t) → ∃ θ N, Nat.Coprime N p ∧ normProduct.IsBoundedIsogeny D D N θ ∧
  θ ∈ Algebra.adjoin ℚ {ad D.L ℚ (matrixCentralizer t)} ∧ ∀ m : ℕ, 0 < m → ∀ a, θ ^ m *ᵥ a = a ↔ ad D.L ℚ (matrixCentralizer t) *ᵥ a = 0
def AdKernelInvariantUnderLift : Prop := forAllLargePrimeData fun {D _ p _} e _ => ∀ (P : CoordinateFamily e) b γ η j (t : Vec2 D.n ℤ), ExpansionTermIndex P b γ → weightAt P γ η j → LinearGroup.IsKilledByAd D P.y (matrixCentralizer t) →
  η *ᵥ alpha_coroot p (matrixCentralizer t) = alpha_coroot p (matrixCentralizer t) → ∀ a, ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ a = 0 ↔
    ad e.H.L ℂ (P.E *ᵥ fun i => (t i : ℂ)) *ᵥ e.C j *ᵥ a = 0
def AlgebraicLipschitzFamilyCoincidence : Prop := ∀ (𝕜 : Type) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] (ι ι' κ : Type) [Fintype ι] [Fintype ι'] [Fintype κ]
  (G : (ι → 𝕜) × (ι' → 𝕜) → κ → 𝕜) G' (φ : ℕ → (ι → 𝕜) → ι' → 𝕜) (ε : ℕ → NNReal) (r : ℝ), 0 < r → HasStrictFDerivAt (𝕜 := 𝕜) G G' 0 →
  Function.Injective G' → Tendsto ε atTop (𝓝 0) → (∀ n, LipschitzOnWith (ε n) (φ n) (Metric.ball 0 r) ∧ ‖φ n 0‖ ≤ ε n) →
  (∀ I : Option ι → κ, ∃ R : MvPolynomial (Option ι) 𝕜, R ≠ 0 ∧ ∀ n, ∀ z ∈ Metric.ball 0 r,
    MvPolynomial.eval (G (z, φ n z) ∘ I) R = 0) → ∃ n n', n ≠ n' ∧ ∃ z ∈ Metric.ball 0 r, φ n =ᶠ[𝓝 z] φ n'
def BoundedWiringExists : Prop := forAllLargePrimeData fun {_ C p _} e _ => ∀ (P : CoordinateFamily e) h, HasCompatibleGaloisLift P h → ∃ (i : _) (G : Fin (C.r 3) → MvPowerSeries (Fin e.s.m) e.w.V),
  Function.Injective (of fun a k => (MvPowerSeries.coeff (Finsupp.single k 1) (G a)).1).mulVec ∧
  ∀ (ev : MvPowerSeries (Fin e.s.m) e.w.V →ₐ[e.w.V] e.w.V) Q y E,
    SlotIndex P h (∑ k, ((p : ℂ) * (ev (.X k)).1) • Pi.single (e.s.low k).1 1) Q → HasLocalFactorNetwork 3 1 Q y E →
      C.θ 3 y i ≠ 0 ∧ ∀ a, Siegel2.F.embed2 (C.θ 3) i y a = (ev (G a)).1
def liftCondition2 : Prop := forAllLargePrimeData fun {D _ p _} e _ => ∀ U t Λ (P : CoordinateFamily e) b γ η j, GeneralPosition2 D U t P.y → genericFiberImageIsWeightSpace U t Λ P → ExpansionTermIndex P b γ → weightAt P γ η j →
  η *ᵥ alpha_coroot p (matrixCentralizer t) = alpha_coroot p (matrixCentralizer t) → (∀ a ∈ U, η *ᵥ alpha_coroot p a ∈ Submodule.span (HasBoundedProjectiveCoords p) (alpha_coroot p '' (U : Set (Vec2 D.n ℚ)))) →
  ∃ n : ℕ, 0 < n ∧ ∀ a, e.C j ^ n *ᵥ a ∈ perm2 e.toTaggedSlotIndex Λ → compatLocus e.toTaggedSlotIndex Λ a
def PowerSupportFromInputs : Prop := compatibleLevelsExist → RationalImageAndCanonicalHeightBound → tubeRelationProperties → HasInvariantPlacementSize → FrameRigidityStatement → ChartFillsSpecialLocus → ThetaCoordinateCompatibility → PadicEvaluationProperties → GlobalPositivityFromOnePoint → LinearRelationBound → BoundedWiringExists → AlgebraicLipschitzFamilyCoincidence → ZariskiDenseSupportTransfer → liftCondition2
def UnipotentCriterion : Prop := ForAllPrimes fun e _ => ∀ Λ b j ϱ (n : ℕ), 0 < n → (∃ k ∈ FiniteGrowthAlgebra.G e.H ⊤ e.W.toSubring, b = k * e.H.scale2 e.μ e.ϖ) → e.DiagonalTorsion ⊤ ϱ →
  e.isFixedTorusConjugate ϱ b → e.isFixedTorusConjugate ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) → (∀ i i', e.v.ν (((j - 1) ^ e.s.N) i i').1 < 1) →
  (∀ a, e.C j ^ n *ᵥ a ∈ perm2 e.toTaggedSlotIndex Λ → a ∈ perm2 e.toTaggedSlotIndex Λ) →
  (∃ k ∈ FiniteGrowthAlgebra.G e.H Λ e.W.toSubring, b = k * e.H.scale2 e.μ e.ϖ) ∧ ∃ rhoPrime, e.DiagonalTorsion Λ rhoPrime ∧ ∀ g, e.isFixedTorusConjugate ϱ g → e.isFixedTorusConjugate rhoPrime g
def MainReductionFromNeatness : Prop := FiniteGrowthAlgebra.BoundedSeminormKernelGenerators → GlobalPositivityFromOnePoint → WeightSupportKernelCharacterization → AdKernelInvariantUnderLift → liftCondition2 → UnipotentCriterion → FrobeniusLevelReduction

def HasBoundedDenominator2 (B : ℝ) (x : ℂ) : Prop := ∃ d, d ≠ 0 ∧ IsBoundedAlgebraic B d ∧ IsBoundedAlgebraic B (d * x)
def RankEmbeddingsFromSampling : Prop := ∀ D, Top.IsVariableOrZero D → Lie.IsIrreducibleRational D.L → SubdataAndModularForms.hasBoundedRepresentationData D
def GaloisConjugateCurveStability : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) (s : TaggedSlotIndex) K N (g : normProduct.GlobalChartModel C s.s K N) x y E (σ : ℂ ≃+* ℂ) u M S Z w w', Top.IsVariableOrZero D → 0 < M →
  3 ∣ M → g.On2 x y E → (∀ r, σ (x r) = x r) → σ (C.ζ 3) = C.ζ 3 → C.GaloisCompatibleData σ y y u → LinearGroup.approxClosure D M S →
  IsNilpotentFrameCurve s E Z w → IsNilpotentFrameCurve s E (σ ∘ Z) w' →
  (∀ᶠ z in 𝓝 (0 : ℂ), w z ∈ S) → ∀ᶠ z in 𝓝 (0 : ℂ), w' z ∈ Siegel2.F.relImage (C.IsConjugateAtLevel σ u M) S
def GaloisStableSpecialFiber (S : Scheme2) : Prop := ∀ D (g : DominatesLogIterates D (S.C D)), Top.IsVariableOrZero D → ∀ a ∈ g.𝒢, ∀ x y E U t (σ : ℂ ≃+* ℂ), a.On2 x y E → GeneralPosition2 D U t y →
  (∀ r, σ (x r) = x r) → ∀ z ∈ E.mulVec '' compatibleVectors D U t y, σ ∘ z ∈ E.mulVec '' compatibleVectors D U t y
def AlgebraicSeriesCoeffHeightBound : Prop := ∀ d J : ℕ, ∃ c : ℕ, ∀ (X : ℝ) (τ : Fin d → ℂ) (φ : MvPowerSeries (Fin d) ℂ) (P : MvPolynomial (Option (Fin d)) ℂ),
  2 ≤ X → P ≠ 0 → (P.totalDegree : ℝ) ≤ X → (∀ μ, IsBoundedAlgebraic X (P.coeff μ)) → (∀ i, HasBoundedDenominator2 X (τ i)) →
  MvPolynomial.aeval (fun o : Option _ => o.elim φ fun i => .C (τ i) + .X i) P = 0 →
  ∀ ν : _ →₀ ℕ, ν.degree ≤ J → HasBoundedDenominator2 (X ^ c) (φ.coeff ν)
structure Formula {D : Datum2} {C : D.ThetaFamilyData} (s : TaggedSlotIndex) {K N} (g : normProduct.GlobalChartModel C s.s K N) (x : g.R →+* ℂ) {d : ℕ}
    (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : Vec2 s.s.N (MvPowerSeries (Fin d) ℂ)) : Prop where
  pt : (∀ r, (ψ r).constantCoeff = x r) ∧ ∀ a, ψ (g.o a) = .C (x (g.o a))
  low : ActiveKeysBounded s.H s.μ ⊤ W ∧ ∀ i, (W i).constantCoeff = 0
  existsLift2 : ∃ Y : SquareMatrix s.s.N (MvPowerSeries (Fin d) ℂ), Y.map MvPowerSeries.constantCoeff = 1 ∧ isWeightTriangular s.H s.μ (Y * ex s.H W) ∧
    ∀ δ : Derivation ℂ (MvPowerSeries (Fin d) ℂ) (MvPowerSeries (Fin d) ℂ),
      Y.map δ = ad s.H.L _ (∑ j, δ (ψ (g.t j)) • fun c => ψ (g.A j c)) * Y
def ConjugatePairSeriesRelation : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) (s : TaggedSlotIndex) K N (g : normProduct.GlobalChartModel C s.s K N) x y E Λ (q c : SquareMatrix s.s.N ℂ) n δ, g.On2 x y E → Lie.isAutomorphismMatrix s.H.L q →
  isWeightTriangular s.H s.μ q → normProduct.IsBoundedIsogeny D D n δ → normProduct.translateWitt δ y = y → E * normProduct.ratMatrixToComplex δ = c * E → ∃ (I : Fin (negOneWeightCard s Λ) → _) (ψ ψ' : _)
    (W W' Z : Vec2 s.s.N (MvPowerSeries (Fin (negOneWeightCard s Λ)) ℂ)),
    Formula s g x ψ W ∧ Formula s g x ψ' W' ∧ (∀ i, ψ (g.f (I i)) = .C (x (g.f (I i))) + .X i) ∧ ActiveKeysBounded s.H s.μ Λ Z ∧
    Function.Injective (of fun a k => MvPowerSeries.coeff (Finsupp.single k 1) (Z a)).mulVec ∧
    isWeightTriangular s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) ∧ isWeightTriangular s.H s.μ (ex s.H (-W') * c.map MvPowerSeries.C * ex s.H W) ∧
    ∀ R : MvPolynomial (Fin (C.r 3) ⊕ Fin (C.r 3)) ℂ, ControlAssignment s Λ (q * E) {z | MvPolynomial.eval (Sum.elim (Siegel2.F.embed2 (C.θ 3) g.i z)
      (Siegel2.F.embed2 (C.θ 3) g.i (normProduct.translateWitt δ z))) R = 0} → MvPolynomial.aeval (Sum.elim (ψ ∘ g.f) (ψ' ∘ g.f)) R = 0
def LiftCoeffHeightBound : Prop := ∀ (D : Datum2) (C : D.ThetaFamilyData) (s : TaggedSlotIndex) K N (g : normProduct.GlobalChartModel C s.s K N) (d J : ℕ), FiniteDimensional ℚ K → ∃ c : ℕ,
  ∀ (X : ℝ) (x : g.R →+* ℂ) (ψ : g.R →+* MvPowerSeries (Fin d) ℂ) (W : Vec2 s.s.N (MvPowerSeries (Fin d) ℂ)), 2 ≤ X →
    (∀ a, x (g.o a) = (a : K)) → Formula (d := d) s g x ψ W →
    (∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → HasBoundedDenominator2 X ((ψ (g.f j)).coeff ν)) → ∀ i (ν : _ →₀ ℕ), ν.degree ≤ J → HasBoundedDenominator2 (X ^ c) ((W i).coeff ν)
def SupportEquationsHeightBound : Prop := ∀ s : TaggedSlotIndex, (∀ a : Vec2 s.s.N ℂ, (∀ Z, ActiveKeysBounded s.H s.μ ⊤ Z → ∀ i, s.H.wt i ⬝ᵥ s.μ = -1 → (ex s.H Z *ᵥ a) i = 0) → a = 0) →
  ∃ c : ℕ, ∀ (X : ℝ) Λ (q : SquareMatrix s.s.N ℂ) (W Z : Vec2 s.s.N (MvPowerSeries (Fin (negOneWeightCard s Λ)) ℂ)), 2 ≤ X → Lie.isAutomorphismMatrix s.H.L q → ActiveKeysBounded s.H s.μ ⊤ W →
    ActiveKeysBounded s.H s.μ Λ Z → (∀ i, (W i).constantCoeff = 0 ∧ (Z i).constantCoeff = 0) →
    Function.Injective (of fun a k => MvPowerSeries.coeff (Finsupp.single k 1) (Z a)).mulVec →
    isWeightTriangular s.H s.μ (ex s.H (-Z) * q.map MvPowerSeries.C * ex s.H W) → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → HasBoundedDenominator2 X ((W i).coeff ν)) →
    (∃ L : SquareMatrix s.s.N ℂ, (∀ i j, HasBoundedDenominator2 (X ^ c) (L i j)) ∧ ∀ a, compatLocus s Λ (q *ᵥ a) ↔ L *ᵥ a = 0) ∧
      (Λ = ⊤ → (∀ i (ν : _ →₀ ℕ), ν.degree ≤ 3 → HasBoundedDenominator2 X ((Z i).coeff ν)) → ∀ i j, HasBoundedDenominator2 (X ^ c) (q i j))
def boundedFieldExtensionStatement (S : Scheme2) : Prop := ∀ D (g : DominatesLogIterates D (S.C D)), Top.IsVariableOrZero D → SubdataAndModularForms.hasBoundedRepresentationData D → ∃ c : ℕ, ∀ a ∈ g.𝒢, ∀ x y E k η U t (B : ℕ), a.On2 x y E →
  (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η → GeneralPosition2 D U t y → D.PrimePowerOrbitLocalSpec U B → (∀ i, |t i| ≤ B) → ∃ L : Fin 2 → SquareMatrix g.s.N ℂ,
    (∀ l i j, HasBoundedDenominator2 ((Module.finrank ℚ k + η + B + 2) ^ c) (L l i j)) ∧ ∀ z, z ∈ E.mulVec '' compatibleVectors D U t y ↔ ∀ l, L l *ᵥ z = 0
def BoundedFieldExtensionReduction : Prop := ∀ S, GeometricPointStabilizers.DoubleCoverWithSmallBoundary S → GeometricPointStabilizers.uniformRestrictedStabilizerBound → ThetaWithPolyHeightExists → FrameRigidityStatement → ChartFillsSpecialLocus → AdaptedChartExistence → WeightSupportKernelCharacterization → AlgebraicSeriesCoeffHeightBound → ConjugatePairSeriesRelation → LiftCoeffHeightBound → SupportEquationsHeightBound → boundedFieldExtensionStatement S
def BoundedSolutions : Prop := ∀ (κ κ' : Type) [Fintype κ] [Fintype κ'] (𝓡 : Set (MvPolynomial (κ ⊕ κ') ℚ)), ∃ c : ℕ, ∀ (x : κ → ℂ) (k : H.ComplexSubfield) (X : ℝ),
  FiniteDimensional ℚ k → 2 ≤ X → (∀ i, x i ∈ k ∧ HasBoundedDenominator2 X (x i)) → (∃ z : κ' → ℂ, ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0) →
  ∃ (z : κ' → ℂ) (k' : H.ComplexSubfield), k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧
    (∀ i, z i ∈ k' ∧ HasBoundedDenominator2 ((Module.finrank ℚ k + X) ^ c) (z i)) ∧ ∀ f ∈ 𝓡, MvPolynomial.aeval (Sum.elim x z) f = 0
def CartanConjugacy : Prop := ∀ s : TaggedSlotIndex, ∃ c r : ℕ, ∀ (k : H.ComplexSubfield) (X : ℝ) (L : Fin 2 → SquareMatrix s.s.N ℂ) Λ, ∀ q ∈ FiniteGrowthAlgebra.G s.H ⊤ (⊤ : Subring ℂ), FiniteDimensional ℚ k →
  2 ≤ X → (∀ l i j, HasBoundedDenominator2 X (L l i j)) → (∀ σ : ℂ ≃+* ℂ, (∀ a ∈ k, σ a = a) → ∀ z, (∀ l, L l *ᵥ z = 0) → ∀ l, L l *ᵥ (σ ∘ z) = 0) →
  isWeightTriangular s.H s.μ q → (∀ z, q *ᵥ z ∈ perm2 s Λ ↔ ∀ l, L l *ᵥ z = 0) → ∃ (k' : H.ComplexSubfield) (b : Fin r → ℂ), k ≤ k' ∧ FiniteDimensional ℚ k' ∧
    Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧ (∀ i, b i ∈ k' ∧ HasBoundedDenominator2 ((Module.finrank ℚ k + X) ^ c) (b i)) ∧
    ∃ q' ∈ FiniteGrowthAlgebra.G s.H ⊤ (Subring.closure (Set.range b)), isWeightTriangular s.H s.μ q' ∧ ∀ z, q' *ᵥ z ∈ perm2 s Λ ↔ ∀ l, L l *ᵥ z = 0
def BoundedBadPrimeProduct : Prop := ∀ n : ℕ, ∃ c : ℕ, ∀ (k : H.ComplexSubfield) (X : ℝ) (b : Fin n → ℂ), FiniteDimensional ℚ k → 2 ≤ X → (∀ i, b i ∈ k ∧ HasBoundedDenominator2 X (b i)) →
  ∃ (r : ℕ) (_ : NumberField (IntermediateField.adjoin ℚ (Set.range b))), 0 < r ∧ Real.log r ≤ (Module.finrank ℚ k + X) ^ c ∧
    (∀ q : ℕ, q.Prime → (q : ℤ) ∣ NumberField.discr (IntermediateField.adjoin ℚ (Set.range b)) → q ∣ r) ∧
    ∀ p (v : RulePiece p), ¬ p ∣ r → (∀ i, v.ν (b i) ≤ 1) ∧ ((∀ i, v.σ (b i) = b i) →
      ∀ a ∈ IntermediateField.adjoin ℚ (Set.range b), ∀ ε : ℝ, 0 < ε → ∃ q : ℚ, v.ν (a - q) < ε)
def MainTheoremReduction : Prop := ∀ S, Top.RelativeScaledBasisBound → FiniteGrowthAlgebra.BoundedSeminormKernelGenerators → boundedFiberWitnesses → frobeniusLiftsExist → factorization3 → LatticeModel.AdaptedPolynomialBasis → tubeRelationProperties → galoisConjugationProperties → RankEmbeddingsFromSampling → AdaptedChartExistence → GaloisStableSpecialFiber S → boundedFieldExtensionStatement S → CartanConjugacy → BoundedBadPrimeProduct → AuxFieldAndModelExists S
def AuxiliarySchemeReduction : Prop := ∀ S, SubdataAndModularForms.ModelProjectiveEmbeddingBounds S → H.GaloisEquivThetaRatios → GaloisTransportOfHomomorphisms → RankEmbeddingsFromSampling → ThetaCoordinateCompatibility → ResidueBox S

end PureShimura2.TangentSymplecticCorrespondence
