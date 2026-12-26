/- Reading edition
Defines weighted equation systems, regularity of pluricanonical forms at valuations, and
many Prop-valued interfaces covering smooth refinements, local parameters, derivations,
Jacobian expansions, weight bounds at centers and descent of bounded forms to subfields.
-/

import P.Arithmetic.W.WeightedHyperbolicityDefinitions

noncomputable section

open MvPolynomial ArithmeticCore.V.SchemeSetting2 IntermediateField
open scoped ENNReal

namespace ArithmeticCore.PluriformRegularity

variable {L K : Type} [Field L] [Field K] [Algebra L K]

variable (L) in
def HasIndependentResidues (O : ValuationSubring K) {r : ℕ} (z : Fin r → K) : Prop :=
  ∀ P : MvPolynomial (Fin r) L, P ≠ 0 → O.valuation (aeval z P) = 1

def IsDiscreteUniformizer (O : ValuationSubring K) (π : K) : Prop :=
  IsUniformizer3 O π ∧ ∀ a, a ≠ 0 → ∃ j : ℤ, O.valuation a = O.valuation π ^ j

def RefinesCharts (Y' Y : ImportedModel L K) : Prop := ∀ b', ∃ b, Y.chart2 b ≤ Y'.chart2 b'

def CentersRestrictToSubfield (X : ImportedModel L K) {E : IntermediateField L K} (Y : ImportedModel L E) : Prop := ∀ O, IsModelCenter X O →
  O.comap (algebraMap E K) = ⊤ ∨ IsModelCenter Y (O.comap (algebraMap E K))

def IsDualDifferentialBasis {n : ℕ} (D : Fin n → Derivation L K K) (z : Fin n → K) : Prop := (∀ a i, D a (z i) = if a = i then 1 else 0) ∧
  ∀ w, KaehlerDifferential.D L K w = ∑ i, D i w • KaehlerDifferential.D L K (z i)

def jacobianDet7 {p : ℕ} (D : Fin p → Derivation L K K) (y : Fin p → K) : K := (Matrix.of fun a i => D a (y i)).det

def logJacobian4 {p : ℕ} (D : Fin p → Derivation L K K) (u : Fin p → K) : K := (Matrix.of fun a i => D a (u i) / u i).det

namespace WeightedEquationSystem
variable {X : ImportedModel L K} (Δ : WeightedEquationSystem X)

variable (X) in
def empty : WeightedEquationSystem X :=
  ⟨0, 0, fun j => j.elim0, fun j => j.elim0, 1, fun j => j.elim0, one_pos, fun j => j.elim0, fun j => j.elim0⟩

def IsNormalizedDivisorEquationValue (O : ValuationSubring K) (j : Fin Δ.count) (z : K) : Prop := ∃ b l, (∀ i, X.x i / X.x b ∈ O) ∧
  O.valuation z = O.valuation (aeval X.x (Δ.eqn j l) / X.x b ^ Δ.deg j) ∧
    ∀ l', O.valuation (aeval X.x (Δ.eqn j l')) ≤ O.valuation (aeval X.x (Δ.eqn j l))

def IsAdaptedPluriForm {p m : ℕ} (O : ValuationSubring K) (ω : PluriForm2 L K p m) : Prop :=
  ∃ (t : ℕ) (c : Fin t → K) (z : Fin t → Fin m → Fin p → K) (slotIdx3 : Fin t → Fin m → Fin p → Option (Fin Δ.count)),
    (∀ a e i, (slotIdx3 a e i).elim (O.valuation (z a e i) = 1) fun j => Δ.IsNormalizedDivisorEquationValue O j (z a e i) ∨
      (Δ.weight j = 0 ∧ ∃ x, Δ.IsNormalizedDivisorEquationValue O j x ∧ O.valuation x < 1)) ∧
    (∀ a, O.valuation (c a) ^ Δ.level ≤ ∏ e, ∏ i, O.valuation (z a e i) ^ (slotIdx3 a e i).elim 0 Δ.weight) ∧
      ω = ∑ a, (c a / ∏ e, ∏ i, z a e i) • (PiTensorProduct.tprod K fun e => wedgeD2 L p (z a e) : PluriForm2 L K p m)

def HasIndependentRegularPowers {p : ℕ} (m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K) : Prop := 0 < p ∧
  IndependentRatios2 L p m (fun i => scaledWedgePower L m τ (f i)) ∧
    ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) → Δ.IsAdaptedPluriForm O (scaledWedgePower L m τ (f i))

end WeightedEquationSystem

def PluriFormAlgebraicityAndLocalBounds : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K)
  (Δ : WeightedEquationSystem X) (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.HasIndependentRegularPowers m τ f →
  AlgebraicIndependent L τ ∧ (∀ i, IsAlgebraic (adjoin L (Set.range τ)) (f i)) ∧
  ∃ D : Fin p → Derivation L K K, (∀ a i, D a (τ i) = if a = i then 1 else 0) ∧
    ∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → ∃ (u : Fin p → K) (y : K),
      (∀ i, u i ∈ adjoin L (Set.range τ ∪ Set.range f)) ∧ logJacobian4 D u ≠ 0 ∧ y ≠ 0 ∧
      (∀ i, (f i / logJacobian4 D u ^ m) ^ Δ.level / y ^ m ∈ O) ∧ (((∀ i, O.valuation (u i) = 1) ∧ y = 1) ∨
        ∃ x, O.valuation x < 1 ∧ (y = x ^ Δ.level ∨ ∃ j, Δ.IsNormalizedDivisorEquationValue O j x ∧ y = x ^ Δ.weight j))

def DifferentialBasisAndEvaluation : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p : ℕ),
  (∀ τ : Fin p → K, AlgebraicIndependent L τ →
    ∃ D : Fin p → Derivation L K K, ∀ a i, D a (τ i) = if a = i then 1 else 0) ∧
  (∀ τ : Fin p → K, IsTranscendenceBasis L τ →
    Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (τ i)) = ⊤ ∧
      ∀ (m : ℕ) (ω : PluriForm2 L K p m), ∃ f, ω = scaledWedgePower L m τ f) ∧
  ∀ (m : ℕ) (D : Fin p → Derivation L K K), ∃ ev : PluriForm2 L K p m →ₗ[K] K, ∀ z : Fin m → Fin p → K,
    ev (PiTensorProduct.tprod K fun e => wedgeD2 L p (z e)) = ∏ e, jacobianDet7 D (z e)

def SmoothRefinementExists : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (Y : ImportedModel L K),
  ∃ Y' : ImportedModel L K, IsSmoothModel Y' ∧ RefinesCharts Y' Y

def RegularAffineCharts : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K) (n : ℕ),
  HasTrdeg2 L K n → IsSmoothModel X → ∀ b, IsRegularAffineChart n (X.chart2 b)

def ExistsLocalParametersAtClosedPoint : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K) (n : ℕ) b
  (q : PrimeSpectrum (X.chart2 b)), HasTrdeg2 L K n → IsSmoothModel X → q.asIdeal.IsMaximal →
    ∃ z : Fin n → K, spanOver (X.localRing2 b q) z = localMaximalIdeal X b q

def LocalDifferentialSpan : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K) (n : ℕ) b
  (q : PrimeSpectrum (X.chart2 b)) (z : Fin n → K), q.asIdeal.IsMaximal → spanOver (X.localRing2 b q) z = localMaximalIdeal X b q →
    ∀ w ∈ X.localRing2 b q, ∃ c : Fin n → K, (∀ i, c i ∈ X.localRing2 b q) ∧
      KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i)

def ModelHasFiniteTrdeg : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K], Nonempty (ImportedModel L K) → ∃ n, HasTrdeg2 L K n

def ExistsClosedPointLocalRingSubset : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ImportedModel L K) (O : ValuationSubring K),
  (∀ a : L, algebraMap L K a ∈ O) → ∃ (b : _) (q : PrimeSpectrum (X.chart2 b)), q.asIdeal.IsMaximal ∧ X.localRing2 b q ⊆ O

def ModelDivisorHasUniformizerAndConstants : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ImportedModel L K) (O : ValuationSubring K),
  IsModelCenter X O → (∀ a : L, algebraMap L K a ∈ O) ∧ ∃ π, IsDiscreteUniformizer O π

def DivisorialOfModelDivisor : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K) (n : ℕ)
  (O : ValuationSubring K), HasTrdeg2 L K n → IsSmoothModel X → IsModelCenter X O → IsDivisorial2 L n O

def LocalMembershipByValuationTests : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K) (n : ℕ) b
  (q : PrimeSpectrum (X.chart2 b)) (w : K), HasTrdeg2 L K n → IsSmoothModel X →
  (∀ (O : ValuationSubring K) p, O ≠ ⊤ → p ≤ q → (O : Set K) = X.localRing2 b p → w ∈ O) → w ∈ X.localRing2 b q

def FiniteNonUnitCenters : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ImportedModel L K) (a : K), a ≠ 0 →
  {O | IsModelCenter X O ∧ O.valuation a ≠ 1}.Finite

def DivisorialOfNontrivialRestriction : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (E : IntermediateField L K) (n p : ℕ)
  (O : ValuationSubring K), HasTrdeg2 L K n → HasTrdeg2 L E p → IsDivisorial2 L n O → O.comap (algebraMap E K) ≠ ⊤ →
    IsDivisorial2 L p (O.comap (algebraMap E K))

def FiniteSetChartRefinement : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (Y : ImportedModel L K) (T : Finset K),
  ∃ Y' : ImportedModel L K, RefinesCharts Y' Y ∧ ∀ b, ∀ z ∈ T, z ∈ Y'.chart2 b ∨ z⁻¹ ∈ Y'.chart2 b

def ExistsResidueRelationWithUnitDerivative : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (p : ℕ) (O : ValuationSubring K)
  (y : Fin p → K), HasTrdeg2 L K p → O ≠ ⊤ → (∀ a : L, algebraMap L K a ∈ O) → (∀ i, y i ∈ O) →
    ∃ (P : MvPolynomial (Fin p) L) (i : Fin p), O.valuation (aeval y P) < 1 ∧ O.valuation (aeval y (pderiv i P)) = 1

def ModelDivisorCriterion : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (Y : ImportedModel L K) (p : ℕ) b
  (O : ValuationSubring K) (z : Fin (p - 1) → K), HasTrdeg2 L K p → IsSmoothModel Y → O ≠ ⊤ → (∀ a ∈ Y.chart2 b, a ∈ O) →
  HasIndependentResidues L O z → (∀ i, ∃ g ∈ Y.chart2 b, ∃ h ∈ Y.chart2 b, O.valuation h = 1 ∧ z i = g / h) → IsModelCenter Y O

def GenericResidueIndependence : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K)
  (E : IntermediateField L K) (Y : ImportedModel L E) (n p : ℕ), HasTrdeg2 L K n → HasTrdeg2 L E p → IsSmoothModel X →
  ∃ T : Finset K, 0 ∉ T ∧ ∀ O, IsModelCenter X O → (∀ a ∈ T, O.valuation a = 1) →
    (∀ i, O.valuation (Y.x i : K) = 1) ∧ ∃ σ : Fin (p - 1) → Fin (Y.M + 1), HasIndependentResidues L O fun i => (Y.x (σ i) : K)

def RegularIntermediateModelExistence : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K)
  (E : IntermediateField L K), IsSmoothModel X → Nonempty (ImportedModel L E) → ∃ Y : ImportedModel L E, IsSmoothModel Y ∧ CentersRestrictToSubfield X Y

def ExistsLocalDualDerivations : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K) (n : ℕ) b
  (q : PrimeSpectrum (X.chart2 b)) (z : Fin n → K), HasTrdeg2 L K n → q.asIdeal.IsMaximal →
  spanOver (X.localRing2 b q) z = localMaximalIdeal X b q → ∃ D : Fin n → Derivation L K K, IsDualDifferentialBasis D z ∧
    ∀ p ≤ q, ∀ i, ∀ w ∈ X.localRing2 b p, D i w ∈ X.localRing2 b p

def PluriFormJacobianExpansion : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (n p m : ℕ)
  (D : Fin n → Derivation L K K) (z : Fin n → K) (τ : Fin p → K) (f : K), IsDualDifferentialBasis D z → scaledWedgePower L m τ f =
    ∑ J : Fin m → Fin p → Fin n, ((f * ∏ e, jacobianDet7 (D ∘ J e) τ) / (p.factorial : K) ^ m) •
      (PiTensorProduct.tprod K fun e => wedgeD2 L p (z ∘ J e) : PluriForm2 L K p m)

def WedgeAndJacobianComparison : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p : ℕ)
  (τ y : Fin p → E), IsTranscendenceBasis L τ → ∃ j : E, wedgeD2 L p y = j • wedgeD2 L p τ ∧
    ∀ D : Fin p → Derivation L K K, jacobianDet7 D (fun i => (y i : K)) = j * jacobianDet7 D fun i => (τ i : K)

def independenceBaseChange : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p m : ℕ)
  (τ : Fin p → E) (f : Fin (p + 1) → E), AlgebraicIndependent L τ → (IndependentRatios2 L p m (fun i => scaledWedgePower L m τ (f i)) ↔
    IndependentRatios2 L p m fun i => scaledWedgePower L m (fun a => (τ a : K)) (f i : K))

def RegularFormJacobianExpansion : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p m : ℕ)
  (τ : Fin p → E) (g : E) (S : Set E), IsTranscendenceBasis L τ → IsRegularOn2 L p m S (scaledWedgePower L m τ g) →
  ∃ (t : ℕ) (c : Fin t → E) (y : Fin t → Fin m → Fin p → E), (∀ a, c a ∈ S) ∧ (∀ a e i, y a e i ∈ S) ∧
    ∀ D : Fin m → Fin p → Derivation L K K,
      g * ∏ e, jacobianDet7 (D e) (fun i => (τ i : K)) = ∑ a, c a * ∏ e, jacobianDet7 (D e) fun i => (y a e i : K)

def Order : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (E : IntermediateField L K) (p e : ℕ)
  (O : ValuationSubring K) (π : K) (u : E) (D : Fin p → Derivation L K K) (y : Fin p → E), HasTrdeg2 L E p →
  (∀ a : L, algebraMap L K a ∈ O) → IsUniformizer3 O π → IsUniformizer3 (O.comap (algebraMap E K)) u →
  O.valuation (u : K) = O.valuation π ^ e → (∀ a, ∀ w ∈ O, D a w ∈ O) → (∀ i, (y i : K) ∈ O) →
    O.valuation (jacobianDet7 D fun i => (y i : K)) * O.valuation π ≤ O.valuation (u : K) ∧
      ((∀ a, D a π = 0) → O.valuation (jacobianDet7 D fun i => (y i : K)) ≤ O.valuation (u : K))

def CenterWeightDichotomy : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K)
  (Δ : WeightedEquationSystem X) (n : ℕ) b (q : PrimeSpectrum (X.chart2 b)) (z : Fin n → K) ι (D : Fin n → Derivation L K K)
  (O : ValuationSubring K), IsNormalCrossingsChart Δ b q z ι → IsDualDifferentialBasis D z → IsModelCenter X O → X.localRing2 b q ⊆ O →
  (∀ a, ∀ w ∈ O, D a w ∈ O) → orbifoldWeight Δ O = 1 ∨
    ∃ j i, ι j = some i ∧ IsUniformizer3 O (z i) ∧ orbifoldWeight Δ O = (Δ.level : ℝ≥0∞) / Δ.weight j

def LocalWeightedExpansion : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K) (Δ : WeightedEquationSystem X)
  (n p m : ℕ) (E : IntermediateField L K) (Y : ImportedModel L E) (τ : Fin p → E) (g : E) b (q : PrimeSpectrum (X.chart2 b))
  (z : Fin n → K) ι, IsAdmissibleSystem Δ n → CentersRestrictToSubfield X Y → IsTranscendenceBasis L τ →
  IsWeightedBoundedForm Y (ramifiedWeight X (orbifoldWeight Δ) E) (scaledWedgePower L m τ g) → q.asIdeal.IsMaximal →
  IsNormalCrossingsChart Δ b q z ι → HasWeightedExpansion Δ (X.localRing2 b q) z ι (scaledWedgePower L m (fun a => (τ a : K)) (g : K))

def WeightedExpansionIsRegular : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (X : ImportedModel L K) (Δ : WeightedEquationSystem X)
  (n p m : ℕ) b (q : PrimeSpectrum (X.chart2 b)) (z : Fin n → K) ι (ω : PluriForm2 L K p m) (O : ValuationSubring K),
  (∀ j, Δ.weight j ≤ Δ.level) → IsNormalCrossingsChart Δ b q z ι → HasWeightedExpansion Δ (X.localRing2 b q) z ι ω → X.localRing2 b q ⊆ O →
    Δ.IsAdaptedPluriForm O ω

def RegularityOfScaledLogWedge : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (p m : ℕ) (O : ValuationSubring K) (u c : K)
  (w : Fin p → K), IsDiscreteUniformizer O u → (∀ i, w i ≠ 0) → O.valuation c ≤ O.valuation u ^ m →
    IsRegularOn2 L p m (O : Set K) (scaledWedgePower L m w (c / (∏ i, w i) ^ m))

def SubfieldFormsWeightedBounded : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K)
  (Δ : WeightedEquationSystem X) (p m : ℕ) (E : IntermediateField L K) (Y : ImportedModel L E) (τ : Fin p → E) (f : Fin (p + 1) → E),
  HasTrdeg2 L E p → Δ.HasIndependentRegularPowers m (fun a => (τ a : K)) (fun i => (f i : K)) →
    ∀ i, IsWeightedBoundedForm Y (ramifiedWeight X (orbifoldWeight Δ) E) (scaledWedgePower L m τ (f i))

def SubfieldModelExists : Prop := ∀ (L K : Type) [Field L] [Field K] [Algebra L K] (E : IntermediateField L K),
  Nonempty (ImportedModel L K) → Nonempty (ImportedModel L E)

def IntermediateModelForPluriFormData : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K) (Δ : WeightedEquationSystem X)
  (p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), Δ.HasIndependentRegularPowers m τ f → ∃ (E : IntermediateField L K)
    (τ₀ : Fin p → E) (f₀ : Fin (p + 1) → E), Nonempty (ImportedModel L E) ∧ IsRelAlgClosed E ∧
      IsTranscendenceBasis L τ₀ ∧ (∀ a, (τ₀ a : K) = τ a) ∧ ∀ i, (f₀ i : K) = f i

def EmptySystemFormsBounded : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K)
  (E : IntermediateField L K), HasBigBoundedForms E → HasWeightedBigForms (WeightedEquationSystem.empty X) E

def LocalGlobalCriteriaAgree : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (X : ImportedModel L K) (Δ : WeightedEquationSystem X)
  (n p m : ℕ) (τ : Fin p → K) (f : Fin (p + 1) → K), IsAdmissibleSystem Δ n →
    (HasLocalWeightedForms Δ n m τ f ↔ Δ.HasIndependentRegularPowers m τ f)

def SexticTranscendentalCriterion : Prop := ∀ (L K : Type) [Field L] [CharZero L] [Field K] [Algebra L K] (t : K), Transcendental L t →
  (∀ O : ValuationSubring K, (∀ a : L, algebraMap L K a ∈ O) → O.valuation (t ^ 6 - 1) < 1 →
    ∃ ξ, O.valuation ξ < 1 ∧ O.valuation (t ^ 6 - 1) ≤ O.valuation ξ ^ 2) → HasBigBoundedForms (adjoin L {t})

end ArithmeticCore.PluriformRegularity
