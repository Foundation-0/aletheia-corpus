/- Reading edition
States the intermediate propositions on curve subfields, twisted lattice volumes,
multidegree volume bounds and polynomial lattices, together with the implication chain
reducing the final comparison to these steps.
-/

import P.SurfaceInequalities.I.InputStatementsForUniformityProof

noncomputable section

namespace ArithmeticCore.BogomolovMiyaokaYauTheory.budget7

open Module ValuedFunctionFields IntermediateField MvPolynomial
open scoped NNReal Classical Pointwise MonomialOrder

def forAllCurveSubfields (p : ∀ (L Ω K F : Type) [Field L] [Field Ω] [Field K] [Field F] [Algebra L Ω] [Algebra Ω K]
    [Algebra Ω F] [Algebra F K], Ω → Prop) : Prop :=
  ForAllFieldTowers fun L Ω K _ _ _ _ _ t _ => ∀ (F : Type) [Field F] [Algebra Ω F] [Algebra F K] [IsScalarTower Ω F K]
    [IsCurveFunctionField Ω F], p L Ω K F t

def IntersectionPairingAxioms : Prop := ForAllIntersectionPairings fun L Ω K _ _ _ _ _ t x B => B (eval2 K t) (eval2 K t) = 0 ∧
  (∀ D, ∃ q : ℚ, B (eval2 K t) D = q) ∧ B (eval2 K t) (finsetDivisor K ({1, x} : Finset K)) = 1 ∧ Vojta L Ω (eval2 K t) ∧
  ∀ D, Vojta L Ω D → 0 ≤ B (eval2 K t) D

def PlaceValuationCompatibility : Prop := forAllCurveSubfields fun L Ω K F _ _ _ _ _ _ _ _ t => ∀ (P : Place5 Ω F) (b : NormalizedPlace L t),
  ∃ V : ValuationSubring K, IsLocallyApproximable b.1 V ∧ ∀ a : F, algebraMap F K a ∈ V ↔ P.OrderAtLeast3 0 a ∧ b.1 (P.val a) ≤ 1

def LocalData : Prop := forAllCurveFunctionFields fun L Ω K F _ _ _ _ _ _ _ _ t y B =>
  ∃ (E : RationalDivisor K → Divisor2 Ω F) (l : RationalDivisor K → Place5 Ω F → NormalizedPlace L t → ℝ≥0), Loc y B E l

def EvaluationSurjectivity : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] (E : Divisor2 Ω F)
  (Z : Finset (Place5 Ω F)), ∃ ev : F →ₗ[Ω] Z → Ω, (∀ a ∈ riemannRochSpace2 Ω E, ∀ P : Z, ev a P = P.1.val (a * P.1.uniformizer5 ^ E P)) ∧
    riemannRochSpace2 Ω E ⊓ LinearMap.ker ev = riemannRochSpace2 Ω (E - ∑ P ∈ Z, Finsupp.single P 1) ∧
    (2 * (genus2 Ω F : ℤ) + Z.card ≤ E.indexWeight → (riemannRochSpace2 Ω E).map ev = ⊤) ∧
    (E - ∑ P ∈ Z, Finsupp.single P 1 : Divisor2 Ω F).indexWeight = E.indexWeight - Z.card

def CurveDivisorFacts : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F],
  (∀ S : Finset F, HasNonzero2 S → (∀ s ∈ S, s ∈ riemannRochSpace2 Ω (divisorOfFinset Ω S)) ∧ 0 ≤ (divisorOfFinset Ω S).indexWeight ∧ ∀ P : Place5 Ω F,
    divisorOfFinset Ω S P = -low (fun s : S => (s : F)) P ∧ ∃ s ∈ S, s ≠ 0 ∧ P.order3 s = -divisorOfFinset Ω S P) ∧
  (∀ (a : F) (E : Divisor2 Ω F), a ≠ 0 → ∀ φ, a * φ ∈ riemannRochSpace2 Ω (E - principalDivisor Ω a) ↔ φ ∈ riemannRochSpace2 Ω E) ∧
  ∀ u : F, AllNonconstant Ω [u] → {c : Ω | ∃ P : Place5 Ω F, 2 ≤ P.order3 (u - algebraMap Ω F c)}.Finite ∧
    0 < (divisorOfFinset Ω {1, u}).indexWeight

def Good : Prop := forAllCurveSubfields fun L Ω _ F _ _ _ _ _ _ _ _ t => ∀ S : Finset F, HasNonzero2 S → 0 < (divisorOfFinset Ω S).indexWeight →
  ∀ Q : Finset (S → L), 0 ∉ Q → ∃ (l : S → L) (a : F) (Z : Finset (Place5 Ω F)), (∀ z ∈ Q, l ⬝ᵥ z ≠ 0) ∧
    a = ∑ s : S, mapConstant Ω (l s) * (s : F) ∧ ReductionChart L S a Z ∧ ∀ b : NormalizedPlace L t, ∃ P : Place5 Ω F,
      b.1 (P.val (a * P.uniformizer5 ^ divisorOfFinset Ω S P)) = localizationAt (fun s : S => (s : F)) P b.1

def EquivariantFiltrationPair : Prop := forAllCurveFunctionFields fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : RationalDivisor K → Place5 Ω F → NormalizedPlace L t → ℝ≥0),
  Loc y B E l → ∀ S : Finset F, HasNonzero2 S → 0 < (divisorOfFinset Ω S).indexWeight → ∀ (J : Type) [Fintype J] (R : J → Finset F),
    (∀ j, HasNonzero2 (R j)) → ∃ a Z, ReductionChart L S a Z ∧ ∀ α : J →₀ ℕ, scaledIntersection Ω y B (mono (fun j => finsetDivisor K (R j)) α) (finsetDivisor K S) =
      -∑ P ∈ Z, mean2 fun b => size2 (l (finsetDivisor K (∏ j, R j ^ α j)) P b)

def FinitelyManyBadConstants : Prop := forAllCurveFunctionFields fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : RationalDivisor K → Place5 Ω F → NormalizedPlace L t → ℝ≥0),
  Loc y B E l → ∀ N (u : F), IsHighDegreeRepresentable L t y B N → AllNonconstant Ω [u] → {c : L | ¬∃ Z : Finset (Place5 Ω F),
    ReductionChart L {1, u} (u - mapConstant Ω c) Z ∧ (∀ P ∈ Z, P.order3 (u - mapConstant Ω c) = 1 ∧ divisorOfFinset Ω {1, u} P = 0 ∧
      ∀ b, l (finsetDivisor K {1, u}) P b = 1) ∧ -∑ P ∈ Z, mean2 (fun b => size2 (l N P b)) ≤ scaledIntersection Ω y B N (finsetDivisor K {1, u})}.Finite

def SectionSpaceDimensionBounds : Prop := forAllCurveFunctionFields fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : RationalDivisor K → Place5 Ω F → NormalizedPlace L t → ℝ≥0),
  Loc y B E l → ∀ N, IsHighDegreeRepresentable L t y B N → (finrank Ω (riemannRochSpace2 Ω (E N)) : ℝ) = fiberEulerCharacteristic t y B N ∧
    ∀ (ν : NormalizedPlace L t → F → ℝ≥0) U, NormBallContained (boundedElements F N) ν U → U ≤ riemannRochSpace2 Ω (E N) ∧
      ∀ b, ∀ a ∈ U, ∀ P : Place5 Ω F, b.1 (P.val (a * P.uniformizer5 ^ E N P)) ≤ l N P b * ν b a

def WittWeightAtLeast : Prop := forAllCurveFunctionFields fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ N (u : F), IsHighDegreeRepresentable L t y B N → AllNonconstant Ω [u] → ∃ C : ℝ,
  ∀ (j : ℕ) (ν : NormalizedPlace L t → F → ℝ≥0) U, NormBallContained (boundedElements F (N + (j : ℚ) • finsetDivisor K {1, u})) ν U →
    (finrank Ω U : ℝ) = fiberEulerCharacteristic t y B (N + (j : ℚ) • finsetDivisor K {1, u}) → avgLogCovolume ν U ≤ j * scaledIntersection Ω y B N (finsetDivisor K {1, u}) + C

def TwistedVolumeLowerStep : Prop := forAllCurveFunctionFields fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ E (l : RationalDivisor K → Place5 Ω F → NormalizedPlace L t → ℝ≥0),
  Loc y B E l → ∀ (S₀ S : Finset F) a Z, IsAdmissible9 Ω S₀ S → ReductionChart L S a Z → ∃ C : ℝ, ∀ (R : Finset F) N N', HasNonzero2 R →
    IsHighDegreeRepresentable L t y B N → MutuallyComparable L Ω N' (N + finsetDivisor K S) → MutuallyComparable L Ω N' (finsetDivisor K S₀ + finsetDivisor K R) →
    ∀ (ν ν' : NormalizedPlace L t → F → ℝ≥0) U U', NormBallContained (boundedElements F N) ν U → (finrank Ω U : ℝ) = fiberEulerCharacteristic t y B N →
      NormBallContained (boundedElements F N') ν' U' → (∀ φ ∈ U, a * φ ∈ U' ∧ ∀ b, ν' b (a * φ) ≤ ν b φ) →
      IsUnitBounded ν' U' (S₀ * R : Finset F) → (finrank Ω U' : ℝ) = fiberEulerCharacteristic t y B N' ∧
        avgLogCovolume ν U - ∑ P ∈ Z, mean2 (fun b => size2 (l (finsetDivisor K R) P b)) - C ≤ avgLogCovolume ν' U'

def StageValueMonotonicity : Prop := forAllCurveFunctionFields fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (J : Type) [Fintype J] (S₀ : Finset F) (S : J → Finset F),
  (∀ j, IsAdmissible9 Ω S₀ (S j)) → ∃ C : ℝ, ∀ j, ∃ (l : S j → L) (a : F), a = ∑ s : S j, mapConstant Ω (l s) * (s : F) ∧
    ∀ α β : J →₀ ℕ, β = α + Finsupp.single j 1 → ∀ (ν ν' : NormalizedPlace L t → F → ℝ≥0) U U',
      NormBallContained (boundedElements F (level2 K S₀ S α)) ν U → (finrank Ω U : ℝ) = fiberEulerCharacteristic t y B (level2 K S₀ S α) →
      NormBallContained (boundedElements F (level2 K S₀ S β)) ν' U' → (∀ φ ∈ U, a * φ ∈ U' ∧ ∀ b, ν' b (a * φ) ≤ ν b φ) →
      IsUnitBounded ν' U' (productSet2 S₀ S β) → (finrank Ω U' : ℝ) = fiberEulerCharacteristic t y B (level2 K S₀ S β) ∧
        avgLogCovolume ν U - scaledIntersection Ω y B (level2 K S₀ S α) (level2 K S₀ S α) / 2 - C ≤
          avgLogCovolume ν' U' - scaledIntersection Ω y B (level2 K S₀ S β) (level2 K S₀ S β) / 2

def MultiDegreeVolumeLowerBound : Prop := forAllCurveFunctionFields fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (J : Type) [Fintype J] [Nonempty J] (S₀ : Finset F)
  (S : J → Finset F), (∀ j, IsAdmissible9 Ω S₀ (S j)) → ∃ C : ℝ, ∀ (α : J →₀ ℕ) (ν : NormalizedPlace L t → F → ℝ≥0) U,
    NormBallContained (boundedElements F (level2 K S₀ S α)) ν U → IsUnitBounded ν U (productSet2 S₀ S α) → (finrank Ω U : ℝ) = fiberEulerCharacteristic t y B (level2 K S₀ S α) ∧
      scaledIntersection Ω y B (level2 K S₀ S α) (level2 K S₀ S α) / 2 - C * (∑ j, (α j : ℝ) + 1) ≤ avgLogCovolume ν U

def FiltrationDimensionBound : Prop := forAllCurveFunctionFields fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (Y ι : Type) [AddCommGroup Y] [Module Ω Y] [Fintype ι]
  [LinearOrder ι] (Λ : ValuationSubring K → Set Y) (p : ι → Y →ₗ[Ω] F) N (ν : NormalizedPlace L t → Y → ℝ≥0) U,
  IsFiltrationCompatible L Λ p N → NormBallContained Λ ν U → ∃ (ν' : ι → NormalizedPlace L t → F → ℝ≥0) (U' : ι → Submodule Ω F),
    finrank Ω U = ∑ i, finrank Ω (U' i) ∧ avgLogCovolume ν U = ∑ i, avgLogCovolume (ν' i) (U' i) ∧
    (∀ i, NormBallContained (boundedElements F (N i)) (ν' i) (U' i) ∧
      ∀ φ ∈ U, (∀ j, i < j → p j φ = 0) → p i φ ∈ U' i ∧ ∀ b, ν' i b (p i φ) ≤ ν b φ) ∧
    ((∀ i, IsHighDegreeRepresentable L t y B (N i)) → (finrank Ω U : ℝ) ≤ ∑ i, fiberEulerCharacteristic t y B (N i) ∧
      ((finrank Ω U : ℝ) = ∑ i, fiberEulerCharacteristic t y B (N i) → ∀ i, (finrank Ω (U' i) : ℝ) = fiberEulerCharacteristic t y B (N i)))

def ListShiftVolumeTransfer (q : ℕ → Prop) : Prop := forAllCurveFunctionFields fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (Y ι : Type) [AddCommGroup Y]
  [Module Ω Y] [Module F Y] [IsScalarTower Ω F Y] [Fintype ι] (Λ : RationalDivisor K → ValuationSubring K → Set Y)
  (N : ι → RationalDivisor K), SectionFamilyProperties L Ω F Λ N → ∀ (l : List F) D (a : ℝ), q l.length → AllNonconstant Ω l →
    (∀ i, IsHighDegreeRepresentable L t y B (N i + D)) → HasWitness L t y B (Λ (D + listPoleDivisor K l)) (fun i => N i + (D + listPoleDivisor K l)) a →
      HasWitness L t y B (Λ D) (fun i => N i + D) (a + l.length)

def WeightIsOne : Prop := ListShiftVolumeTransfer (· = 1)

def ShiftVolumeTransferAll : Prop := ListShiftVolumeTransfer fun _ => True

def MultiDegreeVolumeUpperBound : Prop := forAllCurveFunctionFields fun L Ω K F _ _ _ _ _ _ _ _ t y B => ∀ (J : Type) [Fintype J] [Nonempty J] (S₀ : Finset F)
  (S R : J → Finset F), (∀ j, IsAdmissible9 Ω S₀ (S j) ∧ IsAdmissible9 Ω S₀ (R j) ∧
    ∃ l : List F, AllNonconstant Ω l ∧ MutuallyComparable L Ω (listPoleDivisor K l) (finsetDivisor K (S j) + finsetDivisor K (R j))) →
  ∃ C : ℝ, ∀ (α : J →₀ ℕ) (ν : NormalizedPlace L t → F → ℝ≥0) U, NormBallContained (boundedElements F (level2 K S₀ S α)) ν U →
    (finrank Ω U : ℝ) = fiberEulerCharacteristic t y B (level2 K S₀ S α) →
      avgLogCovolume ν U ≤ scaledIntersection Ω y B (level2 K S₀ S α) (level2 K S₀ S α) / 2 + C * (∑ j, (α j : ℝ) + 1)

def CommonBaseSetExists : Prop := ∀ (Ω F : Type) [Field Ω] [Field F] [Algebra Ω F] [IsCurveFunctionField Ω F] (J : Type) [Fintype J]
  (S : J → Finset F), (∀ j, HasNonzero2 (S j) ∧ 0 < (divisorOfFinset Ω (S j)).indexWeight) → ∃ S₀, ∀ j, IsAdmissible9 Ω S₀ (S j)

def PolynomialLatticeLocalData : Prop := forAllCurveSubfields fun L Ω K F _ _ _ _ _ _ _ _ _ => ForAllImportedChains L Ω K fun _ _ _ _ _ o G e M =>
  ∀ m I, SectionFamilyProperties L Ω F (boundedPolynomials2 F G e m I) (fun α : I => mono M α) ∧ ∀ D, IsLatticeFamily Ω (boundedPolynomials2 F G e m I D) ∧ letI := weightedOrder3 o I
    IsFiltrationCompatible L (boundedPolynomials2 F G e m I D) (fun α : I => (lcoeff F α.1).restrictScalars Ω) fun α => mono M α + D

def CoefficientRealization : Prop := forAllCurveSubfields fun L Ω K F _ _ _ _ _ _ _ _ _ => ForAllImportedChains L Ω K fun _ σ _ _ _ o G e M =>
  ∀ E (H : σ → Finset (σ →₀ F)), LeadingTermFamily L Ω o G e M E H → ∀ S₀ : Finset F, HasNonzero2 S₀ → ∀ m I, VolumeUpperBound o m I → ∀ α ∈ I,
    ∀ s ∈ productSet2 S₀ (fun i => (H i).image (· i)) α, ∃ φ : MvPolynomial σ F,
      (∀ V, Over L Ω V → φ ∈ boundedPolynomials2 F G e m I (finsetDivisor K S₀ + (m : ℚ) • E) V) ∧ (∀ β, α ≺[o] β → φ.coeff β = 0) ∧ φ.coeff α = s

def Top : Prop := forAllCurveFunctionFields fun L Ω K F _ _ _ _ _ _ _ _ t y B => ForAllImportedChains L Ω K fun _ σ _ _ _ o G e M => Nonempty σ →
  ∀ E (H : σ → Finset (σ →₀ F)), LeadingTermFamily L Ω o G e M E H → ∀ S₀, (∀ i, IsAdmissible9 Ω S₀ ((H i).image (· i))) → ∃ C : ℝ,
    ∀ m I, VolumeUpperBound o m I → HasWitness L t y B (boundedPolynomials2 F G e m I (finsetDivisor K S₀ + (m : ℚ) • E))
      (fun α : I => mono M α + (finsetDivisor K S₀ + (m : ℚ) • E)) (C * (m + 1) * I.card)

def Lift : Prop := ForAllIntersectionPairings fun L Ω K _ _ _ _ _ t _ B => ForAllImportedChains L Ω K fun _ σ _ _ _ o G e M => ∀ o' M',
  IsLeadingDivisorBasis L Ω o' G e M' → ∀ X, ∃ (l : List K) (H H' : σ → Finset (σ →₀ K)), AllNonconstant Ω l ∧
    LeadingTermFamily L Ω o G e M (X + listPoleDivisor K l) H ∧ LeadingTermFamily L Ω o' G e M' (X + listPoleDivisor K l) H' ∧
    ∀ i, 0 < B (eval2 K t) (M i + (X + listPoleDivisor K l)) ∧ 0 < B (eval2 K t) (M' i + (X + listPoleDivisor K l))

def CurveSubfieldDescent : Prop := ForAllIntersectionPairings fun L Ω K _ _ _ _ _ _ x _ => ForAllImportedChains L Ω K fun _ σ _ _ _ o G e M => ∀ o' M',
  IsLeadingDivisorBasis L Ω o' G e M' → ∀ X, ∃ (F : Type) (_ : Field F) (_ : Algebra Ω F) (_ : Algebra F K) (_ : IsScalarTower Ω F K)
    (_ : IsCurveFunctionField Ω F) (y : F) (l : List F) (H H' : σ → Finset (σ →₀ F)), algebraMap F K y = x ∧
    AllNonconstant Ω l ∧ LeadingTermFamily L Ω o G e M (X + listPoleDivisor K l) H ∧ LeadingTermFamily L Ω o' G e M' (X + listPoleDivisor K l) H' ∧
    ∀ i, 0 < (divisorOfFinset Ω ((H i).image (· i))).indexWeight ∧ 0 < (divisorOfFinset Ω ((H' i).image (· i))).indexWeight

def NonzeroSectionExists : Prop := ForAllIntersectionPairings fun L Ω K _ _ _ _ _ t _ B => ForAllImportedChains L Ω K fun _ σ _ _ _ o G e M => Nonempty σ →
  ∀ X, ∃ C : ℝ, ∀ m I, VolumeUpperBound o m I → (∀ α ∈ I, C ≤ B (eval2 K t) (mono (fun i => M i + X) α)) →
    C * (m + 1) * I.card < ∑ α ∈ I, B (mono (fun i => M i + X) α) (mono (fun i => M i + X) α) →
      ∃ φ, φ ≠ 0 ∧ ∀ V, Over L Ω V → AdmissibleAction G e m ((m : ℚ) • X) V φ

def FrameHeightBounds : Prop := ForAllIntersectionPairings fun L Ω K _ _ _ _ _ _ _ B => ForAllImportedChains L Ω K fun _ σ _ _ _ _ G e M => Nonempty σ →
  ∀ o' M', IsLeadingDivisorBasis L Ω o' G e M' → ∃ (E D : RationalDivisor K) (C : ℝ), ∀ (m : ℕ) (I : Finset (σ →₀ ℕ)),
    (∀ α, α ∈ I ↔ ∑ i, α i = m) → ∑ α ∈ I, B (mono (fun i => M i + E) α + D) (mono (fun i => M i + E) α + D) ≤
      ∑ α ∈ I, B (mono (fun i => M' i + E) α + D) (mono (fun i => M' i + E) α + D) + C * (m + 1) * I.card

def SelfIntersectionMinimality : Prop := ForAllIntersectionPairings fun L Ω K _ _ _ _ _ _ _ B => ForAllImportedChains L Ω K fun _ _ _ _ _ _ G e M => ∀ o' M',
  IsLeadingDivisorBasis L Ω o' G e M' → ∑ i, B (M i) (M i) ≤ ∑ i, B (M' i) (M' i)

def IntersectionPairingReduction : Prop := Base → ExistenceOfCompatibleCover → CurveDivisorFacts → IntersectionPairingAxioms
def CommonExtensionReduction : Prop := Base → PlaceValuationCompatibility
def LocalDataReduction : Prop := Base → PlaceDominatesSubring → CurveDivisorFacts → PlaceValuationCompatibility → LocalData
def BlockSumReduction : Prop := Base → EvaluationSurjectivity
def CurveFactsReduction : Prop := Base → CurveDivisorFacts
def GrowthFunctionReduction : Prop := Base → FiniteHyperplaneAvoidance2 → CurveDivisorFacts → Good
def FiltrationPairReduction : Prop := Base → CurveDivisorFacts → PlaceValuationCompatibility → Good → EquivariantFiltrationPair
def LocalCountReduction : Prop := Base → CurveDivisorFacts → FinitelyManyBadConstants
def DimensionStep : Prop := Base → PlaceDominatesSubring → SectionSpaceDimensionBounds
def WittWeightReduction : Prop := Base → SupNormDegreeFormula → EvaluationSurjectivity → CurveDivisorFacts → LocalData → FinitelyManyBadConstants → SectionSpaceDimensionBounds → WittWeightAtLeast
def TwistedVolumeStepReduction : Prop := Base → SupNormDegreeFormula → EvaluationSurjectivity → CurveDivisorFacts → SectionSpaceDimensionBounds → TwistedVolumeLowerStep
def StageValueReduction : Prop := Base → CurveDivisorFacts → LocalData → EquivariantFiltrationPair → TwistedVolumeLowerStep → StageValueMonotonicity
def VolumeLowerBoundReduction : Prop := Base → CoefficientNormProperties → CurveDivisorFacts → LocalData → SectionSpaceDimensionBounds → StageValueMonotonicity → MultiDegreeVolumeLowerBound
def WeightedChartVolumeReduction : Prop := Base → PlaceDominatesSubring → GradedProjectionSplit → LocalData → SectionSpaceDimensionBounds → FiltrationDimensionBound
def WeightLevelOneReduction : Prop := IntersectionPairingAxioms → ShiftDoublingSplit → FiltrationDimensionBound → WittWeightAtLeast → WeightIsOne
def SingleShiftInductionReduction : Prop := IntersectionPairingAxioms → WeightIsOne → ShiftVolumeTransferAll
def VolumeUpperBoundReduction : Prop := Base → NormExtensionProperty → CurveDivisorFacts → LocalData → StageValueMonotonicity → ShiftVolumeTransferAll → WittWeightAtLeast → MultiDegreeVolumeUpperBound
def CommonBaseSetReduction : Prop := Base → CurveDivisorFacts → CommonBaseSetExists
def LeadingTermReduction : Prop := CoefficientValuationBound → PolynomialLatticeLocalData
def LeadingCoeffRealization : Prop := CoefficientRealization
def TopVolumeReduction : Prop := Base → CoefficientNormProperties → PolynomialLatticeLocalData → CoefficientRealization → FiltrationDimensionBound → MultiDegreeVolumeLowerBound → Top
def liftStep5 : Prop := IntersectionPairingAxioms → NonconstantRepresentation → UniformRepresentability → Sub → Lift
def CurveDescentReduction : Prop := Base → ExistenceOfCompatibleCover → Lift → CurveSubfieldDescent
def NonzeroSectionReduction : Prop := Base → NonzeroLatticePoint → NonconstantRepresentation → CurveSubfieldDescent → CommonBaseSetExists → PolynomialLatticeLocalData → Top → ShiftVolumeTransferAll → NonzeroSectionExists
def FrameHeightStep : Prop :=
  Base → NonconstantRepresentation → CurveDivisorFacts → LocalData → CurveSubfieldDescent → CommonBaseSetExists → PolynomialLatticeLocalData → Top → FiltrationDimensionBound → MultiDegreeVolumeUpperBound → FrameHeightBounds
def MinimalFlagEnergyReduction : Prop := LeadingDivisorSumInvariance → MonomialMomentIdentity → FrameHeightBounds → SelfIntersectionMinimality

end ArithmeticCore.BogomolovMiyaokaYauTheory.budget7
