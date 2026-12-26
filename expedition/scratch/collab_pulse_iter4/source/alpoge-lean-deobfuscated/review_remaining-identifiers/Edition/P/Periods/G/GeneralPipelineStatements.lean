/- Reading edition
Defines the intermediate statements of the general height argument, covering retractions,
torsion definability, theta addition certificates, separable relations, specialization
bounds and the explicit final constants.
-/

import P.AbelianHeights.P.ProjectiveDescentDataDefinitions
import P.Periods.S.ScaledLevelEstimatesAssembly
import P.Periods.S.SmallHeightThetaRelations
import P.AdditionalResults.E.ExplicitRootDiscriminantConstant

namespace PeriodLatticeRealization.UniformExplicitBoundsForm

open Transcendence.K Torsion5 Matrix AbelianVarietyGalois NumberField Height Module ArithmeticThetaSystem ConcreteEstimates ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm
open scoped Polynomial AlgebraicGeometry

structure IsCompatibleDecomposition {g k G : ℕ} {Γ : Subgroup (RingAut ℂ)} {X : ArithmeticThetaSystem g k Γ} {W : ArithmeticThetaSystem G 1 Γ}
    (ψ : Fin 8 → Hom X W) (χ : Hom W X) (i₀ : Fin 8) : Prop where
  embedding : ∀ i, (ψ i).IsIsometricEmbedding
  scalar : ∃ d : Fin 8 → ℤ, d i₀ = 1 ∧ ∀ i a, χ.real ((ψ i).real a) = d i • a
  hLattice10 : ∀ b, ∃ a : Fin 8 → _, b = ∑ i, (ψ i).hLattice10 (a i)
  real : ∀ b, ∃ a : Fin 8 → _, b = ∑ i, (ψ i).real (a i)

def eightfoldRetractionExists : Prop := forallSystems fun {g _ Γ} X =>
  ∃ (W : ArithmeticThetaSystem (8 * g) 1 Γ) (ψ : Fin 8 → Hom X W) (χ : Hom W X) (i₀ : _), IsCompatibleDecomposition ψ χ i₀

def torsionDefinedOverFinite {g k : ℕ} {Γ : Subgroup (RingAut ℂ)} (X : ArithmeticThetaSystem g k Γ) (e : AlgNumbers →+* ℂ) : Prop := ∀ n : ℕ, n ≠ 0 →
  ∃ Z : Finset AlgNumbers, ∀ σ : Γ, (∀ z ∈ Z, σ.1 (e z) = e z) → ∀ y, n • y = 0 → X.action σ y = y

def retractionTransfersProperties : Prop := forallSystems fun {_ _ Γ} X => ∀ G (W : ArithmeticThetaSystem G 1 Γ) (ψ : Fin 8 → Hom X W) χ i₀, IsCompatibleDecomposition ψ χ i₀ →
  (∀ e, torsionDefinedOverFinite X e → torsionDefinedOverFinite W e) ∧ ∀ σ, (∀ b b', W.ValuesConjugate σ b b' → X.ValuesConjugate σ (χ.real b) (χ.real b')) ∧
    ∀ p, p.Prime → X.FixesPrimeToPTorsion σ p → W.FixesPrimeToPTorsion σ p

noncomputable abbrev levelFourTheta {G : ℕ} (Ω : Matrix (Fin G) (Fin G) ℂ) (b : V (Fin G)) (i : LayeredIndex (Fin G) 4) : ℂ :=
  scaledThetaCoordinate 4 Ω i b

def packedMasksMatchStatement : Prop := ∀ G Γ (W : ArithmeticThetaSystem G 1 Γ) σ b b', W.CancelsOnSteps σ (scaledThetaCoordinate 4 W.Ω) →
  (W.ValuesConjugate σ b b' ↔ ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.ValuesConjugate (levelFourTheta W.Ω) σ.1 b b')

def TorsionFieldDescentStatement : Prop := ∀ (K : ComplexSubfield) [NumberField K] (e : AlgNumbers →+* ℂ) G M (W : ArithmeticThetaSystem G 1 (Invariant2 (e '' K))), G ≠ 0 →
  M ≠ 0 → 4 ∣ M → torsionDefinedOverFinite W e → ∃ (L : ComplexSubfield) (_ : NumberField L) (z : AlgebraicThetaPoint G M L), K ≤ L ∧
    finrank ℚ L ≤ finrank ℚ K * fixedClassDegreeFactorial G 1 M ∧ z.Ω = W.Ω ∧ z.i = e.comp (algebraMap L AlgNumbers) ∧
    ∀ σ : AbelianVarietyGalois.Invariant2 (e '' K),
      (σ.1 ∈ AbelianVarietyGalois.Invariant2 (e '' L) → W.CancelsOnSteps σ (scaledThetaCoordinate 4 W.Ω)) ∧
        ((∀ y, (2 * M ^ 4) • y = 0 → W.action σ y = y) → σ.1 ∈ AbelianVarietyGalois.Invariant2 (e '' L))

def coverTorsionProperties : Prop := forallChartData fun {K _ A e _} c u => ∀ k (Z : ThetaCoordinateUniformization c u k) X, Z.IsLaw2 X →
  torsionDefinedOverFinite X e ∧ ∀ (w : FinitePlace6 K) (E : CoordinateRankEmbedding w) (γ : absoluteGaloisGroup K) (σ : AbelianVarietyGalois.Invariant2 (e '' K)), GoodReduction3 A w → ActsByResiduePower E.e 1 γ.1 →
    (∀ z, σ.1 (e z) = e (γ.1 z)) → X.FixesPrimeToPTorsion σ E.p

def additionCertificateStatement : Prop := ∀ [Algebra AlgNumbers ℂ] G (Ω : Matrix (Fin G) (Fin G) ℂ) (o : LayeredIndex (Fin G) 4 → AlgNumbers) (m : ℕ), CellAssignment Ω →
  LatticeDescription (algebraMap AlgNumbers ℂ) o (trivialAbelianVariety 4 Ω 0) → (∀ b, IsIntegral ℤ (o b) ∧ (o b ≠ 0 → isIntegralDivisorOf (o b) m)) →
    HasIntegralAdditionLaw (levelFourTheta Ω) (4 ^ G * m ^ 2)

def DenominatorClearingStatement : Prop := ∀ (L : ComplexSubfield) [NumberField L] (κ : Type) [Fintype κ] (y : κ → L),
  (y ≠ 0 → ∃ d : L, d ≠ 0 ∧ ∀ i, IsIntegral ℤ (d * y i) ∧ house (d * y i) ≤ Real.exp (2 * logHeight y)) ∧
  ∀ H : ℝ, 0 ≤ H → (∀ i, IsIntegral ℤ (y i) ∧ house (y i) ≤ Real.exp H) → ∃ m : ℕ, m ≠ 0 ∧
    Real.log m ≤ Fintype.card κ * (finrank ℚ L * H) ∧ ∀ i, y i ≠ 0 → isIntegralDivisorOf (y i) m

noncomputable def relationPolynomial2 {L : ComplexSubfield} {G δ : ℕ} (v : (Fin δ → Option (Option (Fin G))) → L) :
    (MvPolynomial (Fin G) AlgNumbers)[X] := ∑ m, .C (.C (v m : AlgNumbers)) * ∏ j, (m j).elim .X fun o => o.elim 1 fun i => .C (.X i)

def isSeparableNonconstant {G : ℕ} (P : (MvPolynomial (Fin G) AlgNumbers)[X]) : Prop :=
  0 < P.natDegree ∧ (P.map (algebraMap _ (FractionRing (MvPolynomial (Fin G) AlgNumbers)))).Separable

def NoHomogeneousRelation {G : ℕ} (Ω : Matrix (Fin G) (Fin G) ℂ) (f : Option (Fin G) → LayeredIndex (Fin G) 4) : Prop :=
  ∀ (Q : MvPolynomial (Option (Fin G)) ℂ) n, Q.IsHomogeneous n → (∀ a, MvPolynomial.eval (trivialAbelianVariety 4 Ω a ∘ f) Q = 0) → Q = 0

def forNormalizedPoints (P : ∀ [Algebra AlgNumbers ℂ] (G M : ℕ) (L : ComplexSubfield) [NumberField L], AlgebraicThetaPoint G M L → Prop) : Prop :=
  ∀ [Algebra AlgNumbers ℂ] G M (L : ComplexSubfield) [NumberField L] (z : AlgebraicThetaPoint G M L), z.i = base_proof L → M ≠ 0 →
    4 * (relationDegree2 G 4).factorial ∣ M → P G M L z

def independentCharsStatement : Prop := forNormalizedPoints fun G _ _ _ z => (∃ f, NoHomogeneousRelation z.Ω f) ∧ HasTranscendenceBound (levelFourTheta z.Ω) G

def separableRelationStatement : Prop := forNormalizedPoints fun G _ L _ z => ∀ f i, NoHomogeneousRelation z.Ω f → let δ := relationDegree2 G 4
  ∃ v : (Fin δ → Option (Option (Fin G))) → L, isSeparableNonconstant (relationPolynomial2 v) ∧
    logHeight v ≤ (G + 2) ^ δ * ((G + 2) ^ δ * finrank ℚ L + δ * logHeight z.y) ∧ ∀ b, levelFourTheta z.Ω b (f none) ≠ 0 →
      (relationPolynomial2 v).eval₂ (MvPolynomial.aeval (coordinateRatio5 (levelFourTheta z.Ω) f b)).toRingHom (chartRatio (levelFourTheta z.Ω) f b i) = 0

def integralSpecializationStatement : Prop := ∀ (L : ComplexSubfield) [NumberField L] (ι : Type) [Fintype ι] (G δ t : ℕ) (H : ℝ)
  (v : ι → (Fin δ → Option (Option (Fin G))) → L), G + δ + Fintype.card ι + finrank ℚ L ≤ t → 0 ≤ H →
  (∀ i, isSeparableNonconstant (relationPolynomial2 (v i)) ∧ ∀ m, IsIntegral ℤ (v i m) ∧ house (v i m) ≤ Real.exp H) →
    ∃ (u₀ : Fin G → ℤ) (n : ℕ), n ≠ 0 ∧ Real.log n ≤ (t + 2) ^ 9 * (1 + H) ∧ ∀ i,
      IsGoodEliminationPolynomial L δ n u₀ (relationPolynomial2 (v i)).leadingCoeff (relationPolynomial2 (v i)).integralNormalization

def denominatorExponentBound (G D : ℕ) : ℕ := let t := G + relationDegree2 G 4 + 16 ^ G + D
  (t + 2) ^ (2 * t + 14)

def AuxiliaryChartBound : Prop := forNormalizedPoints fun G _ L _ z => ∀ f D, NoHomogeneousRelation z.Ω f → finrank ℚ L ≤ D → ∃ n : ℕ, n ≠ 0 ∧
  Real.log n ≤ denominatorExponentBound G D * (1 + logHeight z.y) ∧ HasIntegralAdditionLaw (levelFourTheta z.Ω) n ∧
    ∃ u₀ l Φ, ArithmeticCore.AbelianHeights2.UniformExplicitBoundsForm.ProjectiveChartBounds (levelFourTheta z.Ω) f L (relationDegree2 G 4) n u₀ l Φ

def GenericPointStatement : Prop := forallChartData fun {_ _ A e _} c u => ∀ k (Z : ThetaCoordinateUniformization c u k) X G (W : ArithmeticThetaSystem G 1 _)
  (χ : Hom W X) f, Z.IsLaw2 X → Function.Surjective χ.real → NoHomogeneousRelation W.Ω f → letI := e.toAlgebra
    ∃ b, levelFourTheta W.Ω b (f none) ≠ 0 ∧ AlgebraicIndependent AlgNumbers (coordinateRatio5 (levelFourTheta W.Ω) f b) ∧
      ∀ O : A.X.left.Opens, Nonempty O → ⊤ ≤ (Z.cover (χ.real b)).schemeHom ⁻¹ᵁ O

def scaledLevel (M₀ : ℕ → ℕ) (G : ℕ) : ℕ := M₀ G * (4 * (relationDegree2 G 4).factorial)

def finalHeightConstant (M₀ C : ℕ → ℕ) (g d : ℕ) : ℕ :=
  let D := d * fixedClassDegreeFactorial (8 * g) 1 (scaledLevel M₀ (8 * g))
  denominatorExponentBound (8 * g) D * ((C (8 * g + scaledLevel M₀ (8 * g) + D) + 1) *
    (1 + D * (1 + D.factorial + FieldOfDefinitionBounds.ramificationConst D)))

def MainTheorem : Prop := ArithmeticCore.AbelianHeights2.Semistable2.GenericPointCorrespondence → ∀ M₀ C : ℕ → ℕ, Monotone C → (∀ G, M₀ G ≠ 0) →
  (∀ G M, M ≠ 0 → M₀ G ∣ M → ThetaHeightBound2 G M fun d => C (G + M + d)) → DiscriminantBound2 (finalHeightConstant M₀ C)

structure ScaledLevelEstimates : Prop where
  exists_eightfold_retraction : eightfoldRetractionExists
  retraction_transfers_properties : retractionTransfersProperties
  packed_masks_match : packedMasksMatchStatement
  torsion_field_descent_holds : TorsionFieldDescentStatement
  cover_torsion_properties : coverTorsionProperties
  addition_certificate_holds : additionCertificateStatement
  clear : DenominatorClearingStatement
  independent_chars_exist : independentCharsStatement
  separable_relation_exists : separableRelationStatement
  integral_array_of_height_bounds : DenominatorClearingStatement → integralSpecializationStatement
  denominator : additionCertificateStatement → DenominatorClearingStatement → separableRelationStatement → integralSpecializationStatement → AuxiliaryChartBound
  genericPoint : GenericPointStatement
  main_of_components6 : eightfoldRetractionExists → retractionTransfersProperties → packedMasksMatchStatement → TorsionFieldDescentStatement → coverTorsionProperties → independentCharsStatement → AuxiliaryChartBound →
    GenericPointStatement → MainTheorem

theorem ScaledLevelEstimates.integral_thue_of_pipeline (P : ScaledLevelEstimates) : MainTheorem :=
  P.main_of_components6 P.exists_eightfold_retraction P.retraction_transfers_properties P.packed_masks_match P.torsion_field_descent_holds P.cover_torsion_properties P.independent_chars_exist
    (P.denominator P.addition_certificate_holds P.clear P.separable_relation_exists (P.integral_array_of_height_bounds P.clear)) P.genericPoint

end PeriodLatticeRealization.UniformExplicitBoundsForm
