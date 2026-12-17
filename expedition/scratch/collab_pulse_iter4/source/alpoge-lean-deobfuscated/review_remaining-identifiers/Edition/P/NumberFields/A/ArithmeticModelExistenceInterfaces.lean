/- Reading edition
Defines approximation, reduced basis, bounded plane basis and degree bound statements, and
combines imported inputs to prove that every suitable cone input admits an arithmetic
model with a degree theory.
-/

import P.NumberFields.S.ScalarExtensionAndWittReductionData

open scoped NNReal ENNReal nonZeroDivisors
noncomputable section
namespace ArithmeticCore.NumberFields
open AuxiliaryTheory NumberField Module HeightElimination

def degreeErrorConstant2 (F : Type) [Field F] [NumberField F] : ℝ := 9 * (1 + Real.log (finrank ℚ F)) ^ 2

def isIdealApproxLowerBound {F : Type} [Field F] [NumberField F] (x : mixedEmbedding.mixedSpace F) (ε : ℝ)
    (I : FractionalIdeal (𝓞 F)⁰ F) : Prop :=
  ∀ a ∈ I, ∀ b ∈ I, (a ≠ 0 ∨ b ≠ 0) → ∃ w : InfinitePlace F, √|(discr F : ℝ)| * (FractionalIdeal.absNorm I : ℚ) ≤
    (6 * max (ε * w a) (mixedEmbedding.normAtPlace w (mixedEmbedding F b + x * mixedEmbedding F a) / ε)) ^ finrank ℚ F

def CommonIdealApproximation : Prop := ∀ (F : Type) [Field F] [NumberField F] (I I' : FractionalIdeal (𝓞 F)⁰ F), I ≠ 0 → I' ≠ 0 →
  ∃ x, ∃ ε > (0 : ℝ), isIdealApproxLowerBound x ε I ∧ isIdealApproxLowerBound x ε I'

def LatticeBasisAndCoordinateBounds : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) (b : Fin n → E) (ρ ρ' : ℝ), LinearIndependent ℝ b →
    (∀ x ∈ Submodule.span ℤ (Set.range b), x ≠ 0 → 1 ≤ ρ * ‖x‖) →
    (∀ y ∈ Submodule.span ℝ (Set.range b), y ≠ 0 → isTraceFreeDualVector (Submodule.span ℤ (Set.range b)) y → 1 ≤ ρ' * ‖y‖) →
    ∃ b' : Fin n → E, Submodule.span ℤ (Set.range b') = Submodule.span ℤ (Set.range b) ∧
      (∀ j, ‖b' j‖ ≤ (n : ℝ) ^ (Nat.clog 2 n + 2) * ρ') ∧ ∀ (c : Fin n → ℝ) i, |c i| ≤
        (n : ℝ) ^ (Nat.clog 2 n + 1) * Real.exp (Real.log n * (1 + Real.log n / 2)) * ρ * ‖∑ j, c j • b' j‖

def isHouseBoundedBasis {F n : Type} [Field F] [NumberField F] (e : Basis n ℤ (𝓞 F × 𝓞 F)) : Prop :=
  ∀ (a : 𝓞 F) i j, |(e.repr (a • e j) i : ℝ)| ≤ Real.exp (8 * (1 + Real.log (finrank ℚ F)) ^ 2) * house (a : F)

def BoundedPlaneBasisExistence : Prop := ∀ (F : Type) [Field F] [NumberField F],
  ∃ e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F), isHouseBoundedBasis e

section Laws
variable {A : ArithmeticModel} {F : Type} [Field F] [NumberField F]

structure IntegralBasisChange2 {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (B : ArithmeticModel2 A F) extends ArithmeticRestrictionOfScalars (ω := ω) B where
  pow : ∀ ℓ, TensorIdentityEquivalence (A.pl ℓ).T (B.pl ℓ).T (Fin (finrank ℚ F))
  pow_e_sub : ∀ ℓ ι [Fintype ι] (S : B.M.Sub ι), (pow ℓ).e ι (B.placeImage ℓ S) = A.placeImage ℓ (st.e ι S)
  e_op : ∀ ℓ ι κ [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) X,
    (pow ℓ).e κ (B.op ℓ t X) = ((pow ℓ).e ι X).map (restrictScalarsMatrix ω t)

namespace ArithmeticModel2
variable (B : ArithmeticModel2 A F) {ι κ : Type} [Fintype ι] [Fintype κ]
def opDefect (ℓ : Nat.Primes) (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) : ℝ≥0∞ :=
  (B.pl ℓ).T.rel (B.placeImage ℓ (S.map (toFieldMatrix t))) (B.op ℓ t (B.placeImage ℓ S))
def IsStableUnderIntegers (ℓ : Nat.Primes) (n : B.X ℓ) : Prop := ∀ a : 𝓞 F, B.op ℓ (Matrix.of fun _ _ : Unit => a) n.pt.1 ≤ n.pt.1
end ArithmeticModel2

structure ModelOperatorLaws (B : ArithmeticModel2 A F) : Prop where
  rel : ∀ ℓ {ι κ} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) X Y,
    (B.pl ℓ).T.rel (B.op ℓ t X) (B.op ℓ t Y) ≤ (B.pl ℓ).T.rel X Y
  hInverseSub : ∀ ℓ {ι} [Fintype ι] [DecidableEq ι] (t t' : Matrix ι ι (𝓞 F)) (S : B.M.Sub ι) (n : B.X ℓ), t' * t = 1 →
    B.IsStableUnderIntegers ℓ n → B.localHeight ℓ (S.map (toFieldMatrix t) : B.M.Sub ι) n = B.localHeight ℓ S n
  nu : ∀ ℓ (y : B.M.F), B.isFiniteBasic y → B.IsStableUnderIntegers ℓ ((B.pl ℓ).centeredLift y)

def satisfiesDegreeBound {d : DegreeTheory A} {B : ArithmeticModel2 A F} (dg : ArithmeticDegreeTheory d B) : Prop :=
  ∀ {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι (𝓞 F)) (S : B.M.Sub ι) (c : ℝ) (s : Finset Nat.Primes), B.Generated S →
    0 ≤ c → (∀ k i, logHouse (t k i) ≤ c) → (∀ ℓ, B.opDefect ℓ t S ≠ ∞) ∧
    dg.deg S - dg.deg (S ⊓ SubmoduleModel.Sub.comap2 (toFieldMatrix t) (⊥ : B.M.Sub κ)) - dg.deg (S.map (toFieldMatrix t) : B.M.Sub κ) +
      ∑ ℓ ∈ s, Real.log ℓ * (B.opDefect ℓ t S).toReal ≤ FiniteRankModel.relativeDimension (S.map (toFieldMatrix t) : B.M.Sub κ) * (c + degreeErrorConstant2 F) +
      2 * (sizeLogCost (Fintype.card ι + Fintype.card κ) + (Fintype.card ι + Fintype.card κ) * (1 + Real.log (finrank ℚ F)))
end Laws

def ArithmeticModelExistence : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (F : Type) [Field F] [NumberField F], FrobeniusInvariantImageDimension A →
  ∃ (B : ArithmeticModel2 A F) (dg : ArithmeticDegreeTheory d B), ModelOperatorLaws B ∧ satisfiesDegreeBound dg

def ReducedBasisFromGramSchmidt : Prop := projectionReducedBasisExistence → gramSchmidtDualMinimumBound → gramSchmidtRatioBound → unitriangularReductionBound →
  LatticeBasisAndCoordinateBounds
def PlaneBasisFromReduction : Prop := CommonIdealApproximation → LatticeBasisAndCoordinateBounds → BoundedPlaneBasisExistence
def ScalarExtensionExistenceReduction : Prop := ClosedSystemPowerExistence → PowerActionLift → ForAllScalarExtensions fun {A} {𝔽} _ _ {ω} E => E.GeneratedCompatibilityAndDensity →
  (E.ScalarLocalDefectFormula fun _ _ _ => True) → E.ReductionPreservesDimension2 → E.ReductionCompatibility → E.ReductionDefectSumBound →
  ∃ B : ArithmeticModel2 A 𝔽, Nonempty (IntegralBasisChange2 (ω := ω) B)
def IntegralBasisChangeLaws : Prop := ∀ (A : ArithmeticModel) (F : Type) [Field F] [NumberField F] (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F))
  (B : ArithmeticModel2 A F), IntegralBasisChange2 (ω := ω) B → ModelOperatorLaws B
def DegreeTheoryFromBasisChange : Prop := ∀ (A : ArithmeticModel) (d : DegreeTheory A) (F : Type) [Field F] [NumberField F]
  (ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)) (e : Basis (Fin (finrank ℚ F) ⊕ Fin (finrank ℚ F)) ℤ (𝓞 F × 𝓞 F))
  (B : ArithmeticModel2 A F), isHouseBoundedBasis e → IntegralBasisChange2 (ω := ω) B → ∃ dg : ArithmeticDegreeTheory d B, satisfiesDegreeBound dg

theorem arithmetic_model_exists_of_inputs (hPlaneBasis : BoundedPlaneBasisExistence) (power : ClosedSystemPowerExistence) (act : PowerActionLift) (bounded_images_form_sublattice : ScalarExtensionExistence)
    (scaledPartitionFamily : EquivariantScalarExtensionExistence) (char : LogNormCharacterization) (prime : WittResidueKernelAndUniqueness) (cmFieldPropertiesProof : GeneratedExtensionAndDensity) (hFieldProperties : GeneratedScalarDefectFromLogNorm)
    (hExtensionByDensity : ScalarDefectExtensionByDensity) (hReductionDimension : ReductionDimensionFromScalarDefect) (rw : ScalarExtensionReductionCompatibility) (hDefectBound3 : ReductionDefectBoundFromWittResidues) (powers : ScalarExtensionExistenceReduction)
    (hFrob6 : IntegralBasisChangeLaws) (degree : DegreeTheoryFromBasisChange) : ArithmeticModelExistence := by
  intro A d F _ _ frob
  let ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F) := finBasisOfFinrankEq ℤ (𝓞 F) (RingOfIntegers.rank F)
  obtain ⟨E⟩ := scaledPartitionFamily bounded_images_form_sublattice A.toEquivariantModel F ω
  have index := hExtensionByDensity cmFieldPropertiesProof (hFieldProperties char cmFieldPropertiesProof)
  obtain ⟨B, ⟨powerData⟩⟩ := powers power act A F ω E (cmFieldPropertiesProof A F ω E) (index A F ω E) (hReductionDimension prime index A F ω E frob)
    (rw A F ω E) (hDefectBound3 prime A F ω E)
  obtain ⟨e, he⟩ := hPlaneBasis F
  obtain ⟨dg, hDegree⟩ := degree A d F ω e B he powerData
  exact ⟨B, dg, hFrob6 A F ω B powerData, hDegree⟩

end ArithmeticCore.NumberFields
