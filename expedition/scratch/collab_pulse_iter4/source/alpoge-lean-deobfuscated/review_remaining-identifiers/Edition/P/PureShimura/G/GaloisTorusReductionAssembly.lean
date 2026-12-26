/- Reading edition
States torus tagging, short torsion elements, frame height bounds and shared-channel
generators, then bundles the core hypotheses and records implications from them to uniform
generators and shared-channel data.
-/

import P.PureShimura.T.TorusCentralizerAndCoreReduction
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.SpecialPoints.S.SegmentOutputPredicatesForPrimeReduction
import P.PureShimura.B.BoundedComplexityCoreStatements
import P.PureShimura.I.IsogenyAndFrobeniusAxioms
import P.PureShimura.E.ExpansionAndTorusStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.LatticeModel
open Matrix Datum2 NumberField
open Transfer4 (RulePiece logT Eqv queryKey Lower2 coordWeight)
open SourceHypotheses (shareChannel Condition weightedSimplex)
variable {D : Datum2} {p : ℕ} [Fact p.Prime]
def AuxiliaryGeneratorsAreAutomorphisms : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 10)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e c => (∀ g ∈ e.hImageMem4, ∀ q, inUnipotentClosure D.L (g.map (· q))) ∧
  ∀ g ∈ LinearGroup D p, Lie.isAutomorphismMatrix D.L g ∧ g ^ c ∈ e.hImageMem4
def TorusTagIndexAndInvariance : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 11)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D C p _} e _ => ∀ (r₀ : ℕ) U t y u γ θ N a 𝔱 x δ (f : ℕ), r₀.Prime → 2 < r₀ → r₀ ≠ p → GeneralPosition2 D U t y →
  C.GaloisCompatibleData e.v.σ y y u → HasTaggedMatrixLimit u γ → sameValueAt r₀ (u r₀) 1 → weightedSimplex r₀ u t → thetaChar D t θ N → a ∈ levelCongruenceSet D p 3 → isAdmissibleTorusPoint D 𝔱 x → FixesCombinedOffsets a 𝔱 γ → 0 < f →
  isFixedTorusConjugate D 𝔱 δ → auxWidth p δ * a = a * γ ^ f → (∃ (m : ℕ) (θ' : SquareMatrix D.n ℚ), 0 < m ∧ isFixedTorusConjugate D 𝔱 θ' ∧ auxWidth p θ' * a = a * auxWidth p θ ^ m) →
  BoxTagIndex e γ θ a 𝔱 ∧ (∀ z ∈ 𝔱, a⁻¹ *ᵥ alpha_coroot p z ∈ padicSpan p U) ∧ ∀ g ∈ e.hImageMem4, FixesCombinedOffsets a 𝔱 g → g *ᵥ alpha_coroot p (matrixCentralizer t) = alpha_coroot p (matrixCentralizer t) ∧
    ∀ z ∈ U, g *ᵥ alpha_coroot p z ∈ padicSpan p U
def ShortCommutingTorsionElement : Prop := UniformDedekindZetaZeroFreeRegion → forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 15)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e c => ∀ (P : CoordinateFamily e) b γ θ N a 𝔱 δ₀ (N₀ j : ℕ), ExpansionTermIndex P b γ → Nat.Coprime N p →
  normProduct.IsBoundedIsogeny D D N θ → normProduct.translateWitt θ P.y = P.y → auxWidth p θ * γ = γ * auxWidth p θ → BoxTagIndex e γ θ a 𝔱 → isFixedTorusConjugate D 𝔱 δ₀ → (∀ z, δ₀ *ᵥ z = z → z ∈ 𝔱) →
  0 < N₀ → IsIntegral ℤ ((N₀ : ℚ) • δ₀) → Lower2 (N₀ ^ j) δ₀ → ∃ η j' q, ∃ N' : ℕ, weightAt P γ η j' ∧ FixesCombinedOffsets a 𝔱 η ∧ hasDenominatorBound N' η ∧
    (N' : ℝ) ≤ (N * p + Real.log N₀) ^ c ∧ fixedVectorsCommuteAt D q η ∧
    ((η - 1).map (· q)).rank ≤ (minpoly ℚ_[q.1.1] (η.map (· q))).natDegree - 1
def DiagonalisingFrameHeightBound : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 2)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e c => ∀ Λ ϱ, ∀ j ∈ FiniteGrowthAlgebra.G e.H ⊤ e.W.toSubring, ∀ (E : EnvironmentMatrix e) (δ : SquareMatrix D.n ℚ) x (N : ℕ),
  e.DiagonalTorsion Λ ϱ → e.isFixedTorusConjugate ϱ j → (∀ i, e.H.wt i ≠ 0 → (ϱ⁻¹ * e.C j * ϱ) i i ≠ 1) → E.rank = e.s.N → e.C j * E = E * normProduct.ratMatrixToComplex δ →
  x ∈ D.X → normProduct.IsBoundedIsogeny D D N δ → normProduct.translateWitt δ x = x → ∃ rhoPrime, ∃ B : ℕ, e.DiagonalTorsion Λ rhoPrime ∧ (∀ g, e.isFixedTorusConjugate ϱ g → e.isFixedTorusConjugate rhoPrime g) ∧
    p ^ B ≤ (N * p) ^ c ∧ ∀ i i', e.v.ν (rhoPrime i i') ≤ p ^ B
def TorsionCommutingSubmonoidBound : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 15)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D _ p _} e c => ∀ (P : CoordinateFamily e) b γ (S : Submonoid (SquareMatrix D.n (HasBoundedProjectiveCoords p))) (N : ℕ), ExpansionTermIndex P b γ →
  (∀ η ∈ S, η ∈ e.hImageMem4 ∧ IntegralChangeOfBasis P (P.rightMulA η) ∧ η * γ = γ * η ∧ hasDenominatorBound N η) → (S : Set (SquareMatrix D.n (HasBoundedProjectiveCoords p))).encard ≤ p ^ c
def GaloisSegmentLocalData : Prop := forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 16)) (Sₜ := PureShimuraBounds2.Y.KernelTestBounds.top) fun {D C p _} e c => ∀ (P : CoordinateFamily e) b γ u t θ N (w : ℕ → IntGL D.n) w' 𝔱 U x, ExpansionTermIndex P b γ →
  C.GaloisCompatibleData e.v.σ P.y P.y u → HasTaggedMatrixLimit u γ → Nat.Coprime N p → thetaChar D t θ N → ad D.L ℝ P.y *ᵥ countable_algebraicClosure_rat (matrixCentralizer t) = 0 →
  HasTaggedMatrixLimit (fun M => (w M).1) w' → BoxTagIndex e γ θ w'⁻¹ 𝔱 → x ∈ D.subspaceSlice U P.y → (∀ z ∈ 𝔱, w' *ᵥ alpha_coroot p z ∈ padicSpan p U) →
  (∀ M, logT p M → (w M).1 *ᵥ t = t ∧ ∀ a ∈ U, queryKey (w M).1 *ᵥ a ∈ U) → PureShimuraBounds2.QuantitativeReduction.segmentLocalData (PureShimuraBounds2.QuantitativeReduction.mul_supported D.n) p ((N * p) ^ c) U t P.y x u w 𝔱
def SharedChannelBoundedGenerator : Prop := ∀ r₀ c₁ : ℕ, 0 < r₀ → 0 < c₁ → forAllLargePrimesEnv (degree18 := (PureShimuraBounds2.Y.affineLineGrading 16)) (Sₜ := (PureShimuraBounds2.Y.Condition r₀).conj2 (PureShimuraBounds2.Y.Condition c₁)) fun {_ C p _} e c => ∀ (P : CoordinateFamily e) b γ u E f x w 𝔱 δ₀ δ, ExpansionTermIndex P b γ →
  C.GaloisCompatibleData e.v.σ P.y P.y u → HasTaggedMatrixLimit u γ → shareChannel C e.v r₀ P.y u c₁ E f x w 𝔱 δ₀ δ → PureShimuraBounds2.QuantitativeReduction.hasBoundedIntegralGenerator p (p ^ c) δ
def TorusSemisimpleOrderBound : Prop := ∀ D : Datum2, PureShimuraBounds2.Y.ExponentVector (PureShimuraBounds2.Y.Condition D) (PureShimuraBounds2.Y.affineLineGrading 1) PureShimuraBounds2.Y.Condition fun (c : ℕ) => ∀ 𝔱 x δ₀ δ (N N' : ℕ), isAdmissibleTorusPoint D 𝔱 x → isFixedTorusConjugate D 𝔱 δ₀ → isFixedTorusConjugate D 𝔱 δ → Lower2 N δ₀ →
  D.n ≤ (minpoly ℚ δ₀).natDegree - 1 + Module.finrank ℚ 𝔱 → (minpoly ℚ δ₀).Separable ∧ (∀ a, δ₀ *ᵥ a = a ↔ a ∈ 𝔱) ∧
    (0 < N' → IsIntegral ℤ ((N' : ℚ) • δ) → ∃ d ≤ (N + 2) ^ c, Lower2 (d * N') δ)
def SharedChannelDataExists (S : Scheme2) : Prop := UniformDedekindZetaZeroFreeRegion → ∀ D, Top.IsVariableOrZero D → Lie.IsIrreducibleRational D.L → ∀ (r₀ : ℕ) [Fact r₀.Prime], 2 < r₀ → PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.QuantitativeReduction.paddedTensor S D).conj2 ((PureShimuraBounds2.Y.Condition D).conj2 (PureShimuraBounds2.Y.Condition r₀))) (PureShimuraBounds2.Y.affineLineGrading 37) PureShimuraBounds2.Y.Condition fun (c : ℕ) => PureShimuraBounds2.Y.ExponentVector ((PureShimuraBounds2.QuantitativeReduction.paddedTensor S D).conj2 ((PureShimuraBounds2.Y.Condition D).conj2 (PureShimuraBounds2.Y.Condition r₀))) (PureShimuraBounds2.Y.affineLineGrading 37) PureShimuraBounds2.Y.Condition fun (c' : ℕ) => 0 < c ∧
  ∀ y k η U (t : Vec2 D.n ℤ) (B : ℕ), Condition D r₀ y → (S.C D).Support2 k y → (S.C D).HasIntegralHeightBound k y η → GeneralPosition2 D U t y → D.PrimePowerOrbitLocalSpec U B →
  (∀ i, |t i| ≤ B) → let X : ℝ := Module.finrank ℚ k + η + B + 2
  ∃ (r : ℕ) (k₁ : IntermediateField ℚ ℂ) (_ : NumberField k₁), 0 < r ∧ Real.log r ≤ X ^ c' ∧
    Module.finrank ℚ ↥(k ⊔ k₁) ≤ c' * Module.finrank ℚ k ∧ (∀ q : ℕ, q.Prime → (q : ℤ) ∣ discr k₁ → q ∣ r) ∧
    ∀ p (v : RulePiece p) γ, PadicFrobeniusLift.tailComplementSum v → ¬ p ∣ r → (∀ a ∈ k₁, v.σ a = a) → (S.C D).GaloisCompatibleData v.σ y y γ → sameValueAt r₀ (γ r₀) 1 → weightedSimplex r₀ γ t →
      ∃ E e x w 𝔱 δ₀ δ, shareChannel (S.C D) v r₀ y γ c E e x w 𝔱 δ₀ δ ∧ e ∣ coordWeight c p ∧ (E : ℝ) ≤ (X + p) ^ c' ∧
        PureShimuraBounds2.QuantitativeReduction.segmentLocalData (PureShimuraBounds2.QuantitativeReduction.mul_supported D.n) p E U t y x γ w 𝔱
def CoreHypotheses3 (S : Scheme2) : Prop := EnvironmentExistsForPlace S ∧ RationalFrobeniusLiftExists S ∧ CompatibleRootExtraction ∧ AuxiliaryFamilyExists ∧ GroupStructureAndHeckeTori ∧ IsogenyRelationAxioms ∧ AuxiliaryGeneratorsAreAutomorphisms ∧ ExpansionDataFromGrowth ∧ ExpansionTermSymmetries ∧ ExpansionBaseSeparable ∧ AuxiliaryPrimeCommutingElements ∧ SimultaneousDiagonalisationExists ∧ SlotIndexFromFrameBound ∧ RationalTorusFromCommuting ∧ ThetaBoundForTorusVectors ∧
  TorusFixesAndRegularElement ∧ TorusSemisimpleOrderBound ∧ ArithmeticForwardStepsExist ∧ FormalNeighborRelationAxioms ∧ StabilizerFixesCentralizerModLevel
def CoreYieldsUniformGenerators : Prop := ∀ S, CoreHypotheses3 S → HeightBoundsExist → SharedChannelBoundedGenerator → PadicFrobeniusLift.UniformGeneratorsBounded S
def CoreYieldsSharedChannel : Prop := ∀ S, CoreHypotheses3 S → ExtensionNormalisesBasepoint S → PolynomialHeightBound3 S → BaseRationalAndFrameRefined → TorusTagIndexAndInvariance → ShortCommutingTorsionElement → DiagonalisingFrameHeightBound → GaloisSegmentLocalData → SharedChannelDataExists S
end PureShimura2.LatticeModel
