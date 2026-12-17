/- Reading edition
Defines relation lattices for CM and modular-related coordinates, defect inequalities and
minimal counterexamples, and states the chain of implications reducing the modular
Zilber–Pink finiteness statements to analytic, arithmetic and height inputs.
-/

import Mathlib
import P.AdditionalResults.T.TorusRelationRankReductionChain
import P.AdditionalResults.D.DefectOfModularSubvarieties
import P.AdditionalResults.D.DifferentialFrameDefinitions
import P.AdditionalResults.G.GermAndAnalyticArcFoundations

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ModularZilberPink

open Filter NumberField IsDedekindDomain ModularUnlikelyIntersections CyclicIsogenyBounds TorusUnlikelyIntersections
open ModularFiniteness.Z (hyp EntrywiseAnalyticAt OpenUnitInterval LevelBoundConstants)

noncomputable section

structure Base : Prop where
  b1 : hBOne
  b2 : hMonoParams
  first_index_card_le_two_pow_T : hInitialBound3
  hNormPowBound2 : SubstitutionDerivativeSystem
  hContainsA : HeightProperties2
  valCoords : SmallBasisLemma
  valNorms : AuxiliaryHypothesis
  ext : ResiduePowerLifting
  res : uniformDimensionWitnessBound
  horizontalPoints : DerivationTrDegBound
  p1 : hMulBound6
  p2 : BinaryPolynomial2
  hStep16 : MovingInertiaPrimeIdealLogBound
  transpose_mul_killingForm_comm : MovingInertiaRationalPrimeLogBound
  hBaseInput13 : hKRate
  hRespectsZero : TorusUnlikelyIntersections.eisensteinAnalyticity
  hAdjoint : TorusUnlikelyIntersections.ramanujanIdentities
  t2 : TorusUnlikelyIntersections.hMulLe17
  hEstimate13 : TorusUnlikelyIntersections.hBetaLe5

open Classical in
def relationLattice2 {α : Type} (pred2 : α → Prop) (R : α → α → Prop) : Submodule ℤ (α → ℤ) :=
  Submodule.span ℤ ({v | ∃ i, pred2 i ∧ v = Pi.single i 1} ∪
    {v | ∃ i k, R i k ∧ v = Pi.single i 1 - Pi.single k 1})

def coordinateLattice2 {α : Type} (T : Finset α) : Submodule ℤ (α → ℤ) := relationLattice2 (fun i => i ∈ T) fun i k => i = k

def relationLattice {α : Type} (x : α → ℂ) : Submodule ℤ (α → ℤ) :=
  relationLattice2 (fun i => IsCM2 (x i)) fun i k => ∃ N, IsModularRelated N (x i) (x k)

def algebraicModularLattice {α : Type} (x : α → ℂ) : Submodule ℤ (α → ℤ) :=
  relationLattice2 (fun i => IsAlgebraic ℚ (x i)) fun i k => ∃ N, IsModularRelated N (x i) (x k)

def eventuallyModularRelated {α : Type} (x : ℕ → α → ℂ) (i k : α) : Prop := ∃ N, ∀ᶠ m in hyp, IsModularRelated N (x m i) (x m k)

def eventualCmLattice {α : Type} (x : ℕ → α → ℂ) : Submodule ℤ (α → ℤ) :=
  relationLattice2 (fun i => ∃ c, IsCM2 c ∧ ∀ᶠ m in hyp, x m i = c) (eventuallyModularRelated x)

def eventualAlgebraicLattice {α : Type} (x : ℕ → α → ℂ) : Submodule ℤ (α → ℤ) :=
  relationLattice2 (fun i => ∀ᶠ m in hyp, IsAlgebraic ℚ (x m i)) (eventuallyModularRelated x)

def hcLe2 {α : Type} (x : α → AlgNumbers) : α → ℂ := fun i => (x i : ℂ)

def prob {F α ι : Type} (x : ℕ → α → F) (y : ℕ → ι → F) : ℕ → α ⊕ ι → F := fun m => Sum.elim (x m) (y m)

def hTwoLeX2 {a n : ℕ} (x : ℕ → Fin a → AlgNumbers) (y : ℕ → Fin n → AlgNumbers) (m : ℕ) : ℕ := degree4 (prob x y m) + 2
def bracket_h_e_self {a n : ℕ} (x : ℕ → Fin a → AlgNumbers) (y : ℕ → Fin n → AlgNumbers) (m : ℕ) : ℝ := totalAffineHeight (x m) + totalAffineHeight (y m)

def DefectBoundInDimension (a n : ℕ) : Prop :=
  ∀ (x : ℕ → Fin a → AlgNumbers) (y : ℕ → Fin n → AlgNumbers), (∀ m, arithmeticSubgroup (y m)) → eventualCmLattice (fun m => hcLe2 (x m)) = ⊥ →
    eventualRelationLattice y = ⊥ → ∀ᶠ m in hyp, latticeRank (relationLattice (hcLe2 (x m))) + latticeRank (logBalancedWordCount (y m)) ≤ rangeTrDeg ℚ (intStep (prob x y))

def StrictDefectCondition {a n : ℕ} (x : ℕ → Fin a → AlgNumbers) (y : ℕ → Fin n → AlgNumbers) : Prop :=
  ∀ (T : Finset (Fin a)) (k : ℕ) (b : Fin k → Fin n → ℤ), (T ≠ Finset.univ ∨ k < n) →
    LinearIndependent ℤ b → ∀ᶠ m in hyp, rangeTrDeg ℚ (intStep (prob x y)) + T.card + k <
      rangeTrDeg ℚ (intStep (prob (fun m (i : T) => x m i) fun m => scale2 b (y m))) + latticeRank (coordinateLattice2 T ⊔ relationLattice (hcLe2 (x m))) +
        latticeRank (Submodule.span ℤ (Set.range b) ⊔ logBalancedWordCount (y m))

def IsMinimalCounterexample {a n : ℕ} (x : ℕ → Fin a → AlgNumbers) (y : ℕ → Fin n → AlgNumbers) : Prop :=
  0 < a + n ∧ (∀ m, arithmeticSubgroup (y m)) ∧ eventualCmLattice (fun m => hcLe2 (x m)) = ⊥ ∧ eventualRelationLattice y = ⊥ ∧ StrictDefectCondition x y

def ExistsUniformConstants : Prop := ∃ c κ : ℝ, LevelBoundConstants c κ

open Classical in
def hNPos4 : Prop :=
  ∀ (α : Type) [Fintype α] (pred2 : α → Prop) (R : α → α → Prop), Equivalence R →
    (∀ i k, R i k → pred2 i → pred2 k) →
    (∀ v : α → ℤ, v ∈ relationLattice2 pred2 R ↔ ∀ i, ¬ pred2 i → ∑ k ∈ Finset.univ.filter (fun k => R i k), v k = 0) ∧
    (∃ T : Finset α, (∀ i ∈ T, ¬ pred2 i) ∧ (∀ i ∈ T, ∀ k ∈ T, R i k → i = k) ∧
      ∀ i, ¬ pred2 i → ∃ k ∈ T, R k i) ∧
    (∀ T : Finset α, (∀ i ∈ T, ¬ pred2 i) → (∀ i ∈ T, ∀ k ∈ T, R i k → i = k) →
      T.card + latticeRank (relationLattice2 pred2 R) ≤ Fintype.card α) ∧
    (∀ T : Finset α, (∀ i, ¬ pred2 i → ∃ k ∈ T, R k i) → Fintype.card α ≤ T.card + latticeRank (relationLattice2 pred2 R)) ∧
    ∀ T : Finset α, latticeRank (coordinateLattice2 T) = T.card ∧
      coordinateLattice2 T ⊔ relationLattice2 pred2 R = relationLattice2 (fun i => pred2 i ∨ ∃ k ∈ T, R k i) R ∧
      latticeRank (coordinateLattice2 T ⊓ relationLattice2 pred2 R) = latticeRank (relationLattice2 (fun i : T => pred2 i) fun i k : T => R i k)

def ModularRelationAxioms : Prop :=
  (∀ x : ℂ, IsModularRelated 1 x x) ∧ (∀ N x y, IsModularRelated N x y → IsModularRelated N y x ∧ 1 ≤ N ∧ (IsCM2 x ↔ IsCM2 y) ∧
    (IsAlgebraic ℚ x ↔ IsAlgebraic ℚ y)) ∧
  (∀ N M x y w, IsModularRelated N x y → IsModularRelated M y w → ∃ K ≤ N * M, IsModularRelated K x w) ∧
  (∀ N x, {y | IsModularRelated N x y}.Finite ∧ {y | IsModularRelated N x y}.ncard ≤ N ^ 4) ∧
  (∀ x, (IsCM2 x ↔ ∃ N, 2 ≤ N ∧ IsModularRelated N x x) ∧ (IsCM2 x → IsAlgebraic ℚ x)) ∧
  (∀ N, 2 ≤ N → {x | IsModularRelated N x x}.Finite) ∧
  (∀ (σ : absoluteGaloisGroup2) (x y : AlgNumbers) (N : ℕ), (IsModularRelated N (σ x : AlgNumbers) (σ y : AlgNumbers) ↔ IsModularRelated N x y) ∧
    (IsCM2 (σ x : AlgNumbers) ↔ IsCM2 x)) ∧
  ∀ (α : Type) [Fintype α] (x : ℕ → α → ℂ), Equivalence (eventuallyModularRelated x) ∧
    (∀ i k, eventuallyModularRelated x i k → (∃ c, IsCM2 c ∧ ∀ᶠ m in hyp, x m i = c) → ∃ c, IsCM2 c ∧ ∀ᶠ m in hyp, x m k = c) ∧
    (∀ᶠ m in hyp, eventualCmLattice x ≤ relationLattice (x m)) ∧ ∀ᶠ m in hyp, eventualAlgebraicLattice x ≤ algebraicModularLattice (x m)

def ExistsFrobFrameOperator : Prop :=
  ∃ (c : ℕ) (Φ : ℕ → MvPolynomial (Fin 2) ℤ), ∀ N, 1 ≤ N → CyclicIsogenyBounds.G.KernelTestBounds (Φ N) ((N + 1) ^ c) ∧
    (∀ x y : ℂ, MvPolynomial.aeval ![x, y] (Φ N) = 0 ↔ IsModularRelated N x y) ∧
    ∀ (E : Type) [Field E] [CharZero E] (u v : E), MvPolynomial.aeval ![u, v] (Φ N) = 0 →
      IsAlgebraic (IntermediateField.adjoin ℚ {u}) v

def ModularTransformationAxioms : Prop :=
  (∀ (C E ι κ π : Type) [Field C] [Field E] [CharZero C] [CharZero E] [Algebra C E] [Fintype ι]
    [Fintype κ] [Fintype π] (p : π → E) (P : ι → E) (c : κ → E),
    (∀ l, c l ∈ IntermediateField.adjoin ℚ (Set.range P)) →
    (∀ l, IsAlgebraic (IntermediateField.adjoin C (Set.range p)) (c l)) →
      rangeTrDeg C (Sum.elim p P) + rangeTrDeg ℚ c ≤ rangeTrDeg C p + rangeTrDeg ℚ P) ∧
  ∀ (E E' α ι τ κ : Type) [Field E] [Field E'] [CharZero E] [CharZero E'] [Fintype α] [Fintype ι]
    [Fintype τ] [Fintype κ] (x : α → E) (y : ι → E) (x' : α → E') (y' : ι → E') (f : τ → α)
    (b : κ → ι → ℤ), arithmeticSubgroup y → arithmeticSubgroup y' → (∀ G : MvPolynomial (α ⊕ ι) ℤ,
      MvPolynomial.aeval (Sum.elim x y) G = 0 ↔ MvPolynomial.aeval (Sum.elim x' y') G = 0) →
      rangeTrDeg ℚ (Sum.elim (x ∘ f) (scale2 b y)) = rangeTrDeg ℚ (Sum.elim (x' ∘ f) (scale2 b y')) ∧
        rangeTrDeg ℚ (Sum.elim x y) = rangeTrDeg ℚ (Sum.elim x' y')

def ModularHeightBounds : Prop :=
  (ExistsUniformConstants → ∃ j : ℕ, ∀ (ι : Type) [Fintype ι] (P : ι → AlgNumbers) (i k : ι),
    (∀ N, ¬ IsCM2 (P i) → IsModularRelated N (P i) (P k) → N ≤ (degree4 P + 2) ^ j) ∧
    (IsCM2 (P i) → affineHeight2 (P i) ≤ ((degree4 P : ℝ) + 2) ^ j ∧ ∃ N, 2 ≤ N ∧ N ≤ (degree4 P + 2) ^ j ∧ IsModularRelated N (P i) (P i))) ∧
  ∀ (F : Type) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] (l : F), l ≠ 0 → l ≠ 1 →
    affineHeight2 (ModularFiniteness.S.jInvariantLegendre l) ≤ 20 * (affineHeight2 l + 1) ∧ affineHeight2 l ≤ 100 * (affineHeight2 (ModularFiniteness.S.jInvariantLegendre l) + 1)

def UniformConstantsImplication : Prop := RelativeUnitEquationBound → ExistsUniformConstants

def TranscendenceDegreeStep : Prop := Base → ModularTransformationAxioms
def HeightBoundStep : Prop := Base → ModularRelationAxioms → ExistsFrobFrameOperator → ModularHeightBounds
def UnitEquationStep : Prop := Base → UniformConstantsImplication

def DifferentialModularAxSchanuel : Prop :=
  ∀ (C F : Type) [Field C] [Field F] [Algebra C F] [IsAlgClosed C] [CharZero C]
    (D : Derivation C F F), (∀ f : F, D f = 0 → ∃ c : C, algebraMap C F c = f) →
    ∀ (τ ι L : Type) [Fintype τ] [Fintype ι] [Fintype L] (t P Q R : τ → F) (η : ι → F) (c : L → ι → C)
      (w : L → F), (∀ i, D (t i) ≠ 0) → (∀ i, Q i ^ 3 ≠ R i ^ 2) →
      (∀ i, D (P i) = D (t i) * (P i ^ 2 - Q i) ∧ D (Q i) = D (t i) * (4 * (P i * Q i - R i)) ∧
        D (R i) = D (t i) * (6 * (P i * R i - Q i ^ 2))) → arithmeticSubgroup η →
      (∀ lam : L → C, (∑ l, lam l • c l) ∈ latticeSpan C (constantRelationLattice C η) → lam = 0) →
      (∀ l, D (w l) = ∑ i, c l i • (D (η i) / η i)) → (Nonempty τ ∨ ∃ i, D (η i) ≠ 0) →
      Fintype.card τ + Fintype.card L + 1 ≤ rangeTrDeg C (Sum.elim t w) + rangeTrDeg C (Sum.elim (ModularFiniteness.jInvariantFromQR Q R) η) ∨
        ∃ i k : τ, i ≠ k ∧ ModularFiniteness.growthRate C ({t i, t k} : Set F) ≤ 1 ∧
          ModularFiniteness.growthRate C ({ModularFiniteness.jInvariantFromQR Q R i, ModularFiniteness.jInvariantFromQR Q R k} : Set F) ≤ 1

instance analyticGermIsDomain : IsDomain EntrywiseAnalyticAt := ModularFiniteness.Z.GermAnalyticFoundations.analytic_domain_holds

abbrev relMatrix : Type := FractionRing EntrywiseAnalyticAt

def toM {κ : Type} (f : κ → EntrywiseAnalyticAt) : κ → relMatrix := fun i => algebraMap EntrywiseAnalyticAt relMatrix (f i)

def smallCols (f : EntrywiseAnalyticAt) : Prop := ∃ c : ℂ, ∀ s : OpenUnitInterval, (f : OpenUnitInterval → ℂ) s = c

def Uniform2 {α ι : Type} (z x : α → EntrywiseAnalyticAt) (w η : ι → EntrywiseAnalyticAt) : Prop :=
  (∀ i (s : OpenUnitInterval), 0 < ((z i : OpenUnitInterval → ℂ) s).im ∧ (x i : OpenUnitInterval → ℂ) s = ModularFiniteness.jComplex ((z i : OpenUnitInterval → ℂ) s)) ∧
    ∀ j (s : OpenUnitInterval), (η j : OpenUnitInterval → ℂ) s = ModularFiniteness.F.hIdem4 ((w j : OpenUnitInterval → ℂ) s)

def AnalyticModularAxSchanuel : Prop :=
  ∀ (τ ι L : Type) [Fintype τ] [Fintype ι] [Fintype L] (z x : ℕ → τ → EntrywiseAnalyticAt) (w η : ℕ → ι → EntrywiseAnalyticAt)
    (c : L → ι → ℤ), (∀ᶠ m in hyp, Uniform2 (z m) (x m) (w m) (η m) ∧ ∀ i, ¬ smallCols (z m i)) →
    (∀ i k N, i ≠ k → ¬ ∀ᶠ m in hyp, ∀ s : OpenUnitInterval, IsModularRelated N ((x m i : OpenUnitInterval → ℂ) s) ((x m k : OpenUnitInterval → ℂ) s)) →
    (∀ lam : L → ℤ, (∀ᶠ m in hyp, smallCols (∑ j, (∑ l, lam l * c l j) • w m j)) → lam = 0) →
    (Nonempty τ ∨ ∃ j, ∀ᶠ m in hyp, ¬ smallCols (w m j)) →
      Fintype.card τ + Fintype.card L + 1 ≤
        germTrDeg2 ℂ (fun m => toM (Sum.elim (z m) fun l => ∑ j, c l j • w m j)) +
          germTrDeg2 ℂ (fun m => toM (Sum.elim (x m) (η m)))

def nonconstantRatioHasCurve : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (ξ : α → ℂ) (y : ι → ℂ) (I : Finset (α ⊕ ι)), arithmeticSubgroup y →
    AlgebraicIndependent AlgNumbers (fun i : I => Sum.elim ξ y i) →
    (∀ i, IsAlgebraic (IntermediateField.adjoin AlgNumbers (Set.range fun i : I => Sum.elim ξ y i))
      (Sum.elim ξ y i)) →
    ∃ (z x : α → EntrywiseAnalyticAt) (w η : ι → EntrywiseAnalyticAt), Uniform2 z x w η ∧
      (∀ G : MvPolynomial (α ⊕ ι) AlgNumbers, (∀ s : OpenUnitInterval, MvPolynomial.aeval
        (fun i => ((Sum.elim x η i : EntrywiseAnalyticAt) : OpenUnitInterval → ℂ) s) G = 0) ↔ MvPolynomial.aeval (Sum.elim ξ y) G = 0) ∧
      (∀ i ∈ I, ∃ u v : ℂ, ∀ s : OpenUnitInterval, ((Sum.elim z w i : EntrywiseAnalyticAt) : OpenUnitInterval → ℂ) s = u + v * ((s : ℝ) : ℂ)) ∧
      (∀ i, smallCols (z i) ↔ IsAlgebraic ℚ (ξ i)) ∧ ∀ b : ι → ℤ, smallCols (∑ j, b j • w j) ↔ b ∈ constantRelationLattice AlgNumbers y

def LatticeDegreeInequality : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (ξ : ℕ → α → ℂ) (η : ℕ → ι → ℂ), (∀ m, arithmeticSubgroup (η m)) →
    ∀ᶠ m in hyp, latticeRank (algebraicModularLattice (ξ m)) + latticeRank (constantRelationLattice AlgNumbers (η m)) + rangeTrDeg AlgNumbers (prob ξ η m) ≤
      latticeRank (eventualAlgebraicLattice ξ) + latticeRank (eventualConstantRelationLattice AlgNumbers η) + germTrDeg2 AlgNumbers (prob ξ η)

def DifferentialAxStep : Prop := Base → DifferentialModularAxSchanuel
def AnalyticAxStep : Prop := Base → DifferentialModularAxSchanuel → AnalyticModularAxSchanuel
def CurveRealizationStep : Prop := Base → nonconstantRatioHasCurve
def GenericSpecializationStep2 : Prop := Base → hNPos4 → ModularRelationAxioms → ExistsFrobFrameOperator → AnalyticModularAxSchanuel → nonconstantRatioHasCurve → LatticeDegreeInequality

def hSqLeCube : Prop :=
  ∀ (a n : ℕ) (x : ℕ → Fin a → AlgNumbers) (y : ℕ → Fin n → AlgNumbers), (∀ a' n', a' + n' < a + n → DefectBoundInDimension a' n') →
    (∀ m, arithmeticSubgroup (y m)) → eventualCmLattice (fun m => hcLe2 (x m)) = ⊥ → eventualRelationLattice y = ⊥ →
    (∀ᶠ m in hyp, rangeTrDeg ℚ (intStep (prob x y)) < latticeRank (relationLattice (hcLe2 (x m))) + latticeRank (logBalancedWordCount (y m))) → IsMinimalCounterexample x y

def ConjugationEstimates : Prop :=
  ∀ (a n : ℕ) (x : ℕ → Fin a → AlgNumbers) (y : ℕ → Fin n → AlgNumbers), IsMinimalCounterexample x y →
    (∀ σ : ℕ → absoluteGaloisGroup2, IsMinimalCounterexample (fun m => powAct (σ m) (x m)) fun m => powAct (σ m) (y m)) ∧
    (∀ L : ℕ, ∀ᶠ m in hyp, noSmallOrthogonalVector (y m) L) ∧
    (∀ᶠ m in hyp, ∀ l, IsCM2 (x m l) ∨ ∃ l', l' ≠ l ∧ ∃ N, IsModularRelated N (x m l) (x m l')) ∧
    ∀ hPos13 : ℕ, ∀ᶠ m in hyp, ∀ l l' N, ModularUnlikelyIntersections.IsTranslationBound N (hcLe2 (x m)) l l' → hPos13 < N

def hCubeMul : Prop :=
  ∀ (a n : ℕ) (x : ℕ → Fin a → AlgNumbers) (y : ℕ → Fin n → AlgNumbers), IsMinimalCounterexample x y →
    ∀ B : Submodule ℤ (Fin n → ℤ), latticeRank B < n →
    ∃ (k N : ℕ) (b : Fin k → Fin n → ℤ) (α : Fin (N + 1) → Fin n → ℤ)
      (g : Fin (N + 1) → MvPolynomial (Fin a ⊕ Fin k) ℤ), (∀ l, b l ∈ B) ∧
      (∀ i j, i ≠ j → α i - α j ∉ B) ∧
      ∀ᶠ m in hyp, (∀ i, MvPolynomial.aeval (Sum.elim (x m) (scale2 b (y m))) (g i) ≠ 0) ∧
        ∑ i, MvPolynomial.aeval (Sum.elim (x m) (scale2 b (y m))) (g i) * minorDet3 (α i) (y m) = 0

def CounterexampleSetupStep : Prop := Base → hNPos4 → ModularRelationAxioms → hSqLeCube
def CounterexampleStabilityStep : Prop := Base → hNPos4 → ModularRelationAxioms → ModularTransformationAxioms → ConjugationEstimates
def MonomialRelationStep : Prop := Base → hNPos4 → ModularTransformationAxioms → hCubeMul

def IsAtypicalPairing {a c : ℕ} (pp : Fin c → Fin a × Fin a) (T : Finset (Fin a)) (x : Fin a → ℂ) : Prop :=
  (∀ i ∈ T, ¬ IsCM2 (x i)) ∧ (∀ i ∈ T, ∀ k ∈ T, (∃ N, IsModularRelated N (x i) (x k)) → i = k) ∧
    (∀ e, ((pp e).1 = (pp e).2 ∧ IsCM2 (x (pp e).1)) ∨
      ((pp e).1 ∈ T ∧ (pp e).2 ∉ T ∧ ∃ N, IsModularRelated N (x (pp e).1) (x (pp e).2))) ∧
    ∀ l, l ∉ T → ∃ e, (pp e).2 = l

open Classical in
def IsSpecialApproximant {a n : ℕ} (x : Fin a → AlgNumbers) (y : Fin n → AlgNumbers) (ξ : Fin a → ℂ) (η : Fin n → ℂ) : Prop :=
  (∀ G : MvPolynomial (Fin a ⊕ Fin n) AlgNumbers, MvPolynomial.aeval (Sum.elim ξ η) G = 0 →
    MvPolynomial.aeval (Sum.elim x y) G = 0) ∧ 0 < rangeTrDeg AlgNumbers (Sum.elim ξ η) ∧
  latticeRank (coordinateLattice2 (Finset.univ.filter fun i => IsAlgebraic ℚ (ξ i)) ⊔ relationLattice (hcLe2 x)) + latticeRank (constantRelationLattice AlgNumbers η ⊔ logBalancedWordCount y) ≤
    latticeRank (algebraicModularLattice ξ) + latticeRank (constantRelationLattice AlgNumbers η) + rangeTrDeg AlgNumbers (Sum.elim ξ η)

def hTwoLeC : Prop :=
  ∀ (a n c c' : ℕ) (pp : Fin c → Fin a × Fin a) (T : Finset (Fin a))
    (generators6 : Finset (MvPolynomial (ModularFiniteness.PointCountReduction.FinSumIndex a n) ℂ)) (b : Fin c' → Fin n → ℤ) (p : ModularFiniteness.PointCountReduction.FinSumIndex a n → ℂ)
    (x : Fin a → AlgNumbers) (y : Fin n → AlgNumbers), ModularFiniteness.PointCountReduction.hasAtypicalDeformation pp generators6 b p → ModularFiniteness.PointCountReduction.modular_uniform_below_budget p = Sum.elim (hcLe2 x) (hcLe2 y) →
    IsAtypicalPairing pp T (hcLe2 x) → (∀ v ∈ logBalancedWordCount y, ∃ q : ℤ, q ≠ 0 ∧ q • v ∈ Submodule.span ℤ (Set.range b)) →
      ∃ (ξ : Fin a → ℂ) (η : Fin n → ℂ), arithmeticSubgroup η ∧ (∀ G ∈ generators6, MvPolynomial.eval (Sum.elim ξ η) G = 0) ∧
        IsSpecialApproximant x y ξ η

def PointMorphisms : Prop :=
  ∀ a n : ℕ, ∃ j : ℕ, ∀ (c c' S : ℕ) (pp : Fin c → Fin a × Fin a)
    (generators6 : Finset (MvPolynomial (ModularFiniteness.PointCountReduction.FinSumIndex a n) ℂ)) (b : Fin c' → Fin n → ℤ) (x : Fin a → AlgNumbers)
    (y : Fin n → AlgNumbers), 2 ≤ S → arithmeticSubgroup y → degree4 (Sum.elim x y) ≤ S → totalAffineHeight x + totalAffineHeight y ≤ S →
    (∀ e, ∃ N ≤ S, ModularUnlikelyIntersections.IsTranslationBound N (hcLe2 x) (pp e).1 (pp e).2) → (∀ l, minorDet3 (b l) y = 1 ∧ ∀ i, |b l i| ≤ (S : ℤ)) →
    (∀ G ∈ generators6, MvPolynomial.eval (Sum.elim (hcLe2 x) (hcLe2 y)) G = 0) →
      ∃ ζ : ModularFiniteness.PointCountReduction.FinSumIndex a n → ℂ, ModularFiniteness.PointCountReduction.modular_uniform_below_budget ζ = Sum.elim (hcLe2 x) (hcLe2 y) ∧
        ∃ d : ModularFiniteness.PointCountReduction.MatrixCoeffIndex c c' → ℤ, ModularFiniteness.PointCountReduction.boundedModularSolution pp generators6 ((S : ℝ) ^ j) b d ζ

def HasConjugateSpecialization {a n : ℕ} (x : ℕ → Fin a → AlgNumbers) (y : ℕ → Fin n → AlgNumbers) : Prop :=
  ∃ (σ : ℕ → absoluteGaloisGroup2) (ξ : ℕ → Fin a → ℂ) (η : ℕ → Fin n → ℂ), (∀ m, arithmeticSubgroup (η m)) ∧
    (∀ G : MvPolynomial (Fin a ⊕ Fin n) ℚ, (∀ᶠ m in hyp, MvPolynomial.aeval (prob x y m) G = 0) →
      ∀ᶠ m in hyp, MvPolynomial.aeval (prob ξ η m) G = 0) ∧
    ∀ᶠ m in hyp, IsSpecialApproximant (powAct (σ m) (x m)) (powAct (σ m) (y m)) (ξ m) (η m)

def FieldEmbeddingTransfer : Prop :=
  ExistsUniformConstants → ∀ (a n : ℕ) (x : ℕ → Fin a → AlgNumbers) (y : ℕ → Fin n → AlgNumbers), IsMinimalCounterexample x y →
    (∃ j : ℕ, ∀ᶠ m in hyp, bracket_h_e_self x y m ≤ (hTwoLeX2 x y m : ℝ) ^ j) → HasConjugateSpecialization x y

def DiagonalAbsoluteValueEstimates : Prop := ∀ (a n : ℕ) (x : ℕ → Fin a → AlgNumbers) (y : ℕ → Fin n → AlgNumbers), IsMinimalCounterexample x y → HasConjugateSpecialization x y → False

def ParameterizationStep : Prop := Base → ModularRelationAxioms → PointMorphisms
def PowerSeriesLimitStep : Prop := Base → hNPos4 → ModularRelationAxioms → ExistsFrobFrameOperator → AnalyticModularAxSchanuel → hTwoLeC
def LimitConstructionStep : Prop := Base → hNPos4 → ModularRelationAxioms → ModularHeightBounds → ConjugationEstimates → PointMorphisms → hTwoLeC → ModularFiniteness.PointCountReduction.atypicalPointCount → FieldEmbeddingTransfer
def LimitContradictionStep : Prop := Base → hNPos4 → ModularRelationAxioms → ModularTransformationAxioms → ExistsFrobFrameOperator → ConjugationEstimates → LatticeDegreeInequality → DiagonalAbsoluteValueEstimates

def ComplexModelWithHeights : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (x : ℕ → α → AlgNumbers) (y : ℕ → ι → AlgNumbers) (X : ℕ → ℕ), (∀ m, 2 ≤ X m) →
    (∀ m, arithmeticSubgroup (y m)) → ∃ (ξ : ℕ → α → ℂ) (η : ℕ → ι → ℂ), (∀ m, arithmeticSubgroup (η m)) ∧
      (∀ G : MvPolynomial (α ⊕ ι) ℤ,
        MvPolynomial.aeval (intStep (prob ξ η)) G = 0 ↔ MvPolynomial.aeval (intStep (prob x y)) G = 0) ∧
      ∀ j : ℕ, ∃ j' : ℕ, ∀ᶠ m in hyp, (∀ b : ι → ℤ, (∀ i, |b i| ≤ (X m : ℤ) ^ j) →
        (minorDet3 b (y m) = 1 → minorDet3 b (η m) = 1) ∧ (b ∈ constantRelationLattice AlgNumbers (η m) → affineHeight2 (minorDet3 b (y m)) ≤ (X m : ℝ) ^ j')) ∧
        (∀ i k N, N ≤ X m ^ j → (IsModularRelated N (x m i) (x m k) ↔ IsModularRelated N (ξ m i) (ξ m k))) ∧
        ∀ i, IsAlgebraic ℚ (ξ m i) → affineHeight2 (x m i) ≤ (X m : ℝ) ^ j'

def StabilizerIndexStatement : Prop :=
  ExistsUniformConstants → ∀ (a n : ℕ) (x : ℕ → Fin a → AlgNumbers) (y : ℕ → Fin n → AlgNumbers) (A : ℕ → Fin n → Fin n → ℤ)
    (σ : ℕ → ℕ → absoluteGaloisGroup2), IsMinimalCounterexample x y → Proj y (hTwoLeX2 x y) A →
    (∀ k m, scale2 (A m) (powAct (σ k m) (y m)) = scale2 (A m) (y m)) →
      ∃ i, 1 ≤ i ∧ i ≤ a + n + 1 ∧ ∃ r φ j, ∀ᶠ m in hyp,
        isNearMonomialProduct (hTwoLeX2 x y) (fun k m => powAct (σ k m) (y m)) i r φ j m (powAct (σ i m) (y m)) ∧
        ∀ l, affineHeight2 (x m l) ≤ (hTwoLeX2 x y m : ℝ) ^ j ∨
          ∃ k < i, ∃ l', ∃ N ≤ r, IsModularRelated N (σ k m (x m l') : AlgNumbers) (σ i m (x m l) : AlgNumbers)

def BoundedRatioClasses : Prop :=
  ExistsUniformConstants → ∀ (a n : ℕ) (x : ℕ → Fin a → AlgNumbers) (y : ℕ → Fin n → AlgNumbers) (A : ℕ → Fin n → Fin n → ℤ), IsMinimalCounterexample x y →
    Proj y (hTwoLeX2 x y) A → ∃ t0 j : ℕ, ∀ᶠ m in hyp, ∃ cl : absoluteGaloisGroup2 → Fin (t0 + 1), ∀ σ τ : absoluteGaloisGroup2,
      scale2 (A m) (powAct σ (y m)) = scale2 (A m) (y m) → scale2 (A m) (powAct τ (y m)) = scale2 (A m) (y m) → cl σ = cl τ →
        (∀ l, affineHeight2 (σ (y m l) / τ (y m l)) ≤ (hTwoLeX2 x y m : ℝ) ^ j) ∧
          ∀ l, affineHeight2 (x m l) ≤ (hTwoLeX2 x y m : ℝ) ^ j ∨ σ (x m l) = τ (x m l)

def fixedConjugateOrbit {a n : ℕ} (x : Fin a → AlgNumbers) (y u : Fin n → AlgNumbers) (Y : ℝ) : Set (Fin a ⊕ Fin n → AlgNumbers) :=
  (fun σ => powAct σ (Sum.elim x y)) ''
    {σ | σ ∈ Invariant2 y u Y ∧ ∀ (τ : absoluteGaloisGroup2) (l : Fin a), affineHeight2 (x l) ≤ Y → σ (τ (x l)) = τ (x l)}

def BoundedInvariantCount : Prop :=
  ExistsUniformConstants → ∀ (a n : ℕ) (x : ℕ → Fin a → AlgNumbers) (y : ℕ → Fin n → AlgNumbers) (A : ℕ → Fin n → Fin n → ℤ), IsMinimalCounterexample x y →
    Proj y (hTwoLeX2 x y) A → ∃ μ hJCastNonneg : ℕ, ∀ᶠ m in hyp, ∀ Y : ℝ, (hTwoLeX2 x y m : ℝ) ^ hJCastNonneg ≤ Y →
      (fixedConjugateOrbit (x m) (y m) (scale2 (A m) (y m)) Y).ncard ≤ μ

def MultiplicativeModelStep : Prop := Base → ModularRelationAxioms → ExistsFrobFrameOperator → ComplexModelWithHeights
def ChartExistenceStep : Prop := Base → hNPos4 → ModularRelationAxioms → ModularTransformationAxioms → ModularHeightBounds → ExistsFrobFrameOperator → LatticeDegreeInequality → ConjugationEstimates → ComplexModelWithHeights → StabilizerIndexStatement
def ConjugateClusteringStep : Prop := Base → ModularRelationAxioms → StabilizerIndexStatement → BoundedRatioClasses
def StabilizerCountStep : Prop := Base → hCubeMul → BoundedRatioClasses → BoundedInvariantCount

def JInvariantProperties : Prop :=
  ∀ scale24 : ℕ, 1024 ≤ scale24 → ∃ M : ℕ, ∀ (lam x' : AlgNumbers) (N : ℕ), lam ≠ 0 → lam ≠ 1 →
    ¬ IsCM2 (ModularFiniteness.S.jInvariantLegendre lam : AlgNumbers) → IsModularRelated N (ModularFiniteness.S.jInvariantLegendre lam : AlgNumbers) x' → (M : ℝ) < affineHeight2 lam → M < N →
    ∃ scaledOrbitSet : Finset AlgNumbers, ∀ (SampleDomain : Type) [Field SampleDomain] [NumberField SampleDomain] [IsGalois ℚ SampleDomain] (φ : SampleDomain →+* AlgNumbers)
      (K : IntermediateField ℚ SampleDomain) (l l' : K) (μ : ℕ) (H : Subgroup (SampleDomain ≃ₐ[ℚ] SampleDomain)),
      (∀ z ∈ scaledOrbitSet, z ∈ Set.range φ) → φ l = lam → φ l' = x' → K.fixingSubgroup ≤ H →
      K.fixingSubgroup.relIndex H ≤ μ → ∀ T : Finset (HeightOneSpectrum (𝓞 K)),
        (∀ v ∈ T, v.valuation K l = 1 ∧ v.valuation K (1 - l) = 1 ∧
          (∃ p : ℕ, p.Prime ∧ M < p ∧ ¬ p ∣ 6 * N ∧ (p : 𝓞 K) ∈ v.asIdeal) ∧
          ∃ w : HeightOneSpectrum (𝓞 SampleDomain), w.asIdeal.LiesOver v.asIdeal ∧
            ∃ σ ∈ H, σ ∈ Ideal.inertia (SampleDomain ≃ₐ[ℚ] SampleDomain) w.asIdeal ∧ σ (l : SampleDomain) ≠ (l : SampleDomain)) →
        ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ K : ℝ) * (μ : ℝ) ^ 2 *
          ((10 * (affineHeight2 lam + 1) + 50 * Real.log (6 * N)) / scale24 + M)

def hLambdaBounds : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (φ : K →+* ℂ) (l l' : K) (N : ℕ), l ≠ 0 → l ≠ 1 →
    ¬ IsCM2 (φ (ModularFiniteness.S.jInvariantLegendre l)) → IsModularRelated N (φ (ModularFiniteness.S.jInvariantLegendre l)) (φ l') →
      BadPrimeLogBound K ![l, 1 - l] (Real.log (2 * N) +
        24 * (N : ℝ) ^ (-(1 / 6 : ℝ)) * (2 * (affineHeight2 l + 1) + 20 * Real.log (2 * N)))

def DiscriminantFromInertia : Prop :=
  ∀ (SampleDomain : Type) [Field SampleDomain] [NumberField SampleDomain] [IsGalois ℚ SampleDomain] (K : IntermediateField ℚ SampleDomain) (μ : ℕ)
    (Θ : ℝ) (H : Subgroup (SampleDomain ≃ₐ[ℚ] SampleDomain)) (Ps : Finset ℕ), K.fixingSubgroup ≤ H →
    K.fixingSubgroup.relIndex H ≤ μ →
    (∀ p : ℕ, p.Prime → p ∉ Ps → Module.finrank ℚ K < p ∧ ∀ w : HeightOneSpectrum (𝓞 SampleDomain),
      (p : 𝓞 SampleDomain) ∈ w.asIdeal → Ideal.inertia (SampleDomain ≃ₐ[ℚ] SampleDomain) w.asIdeal ≤ H) →
    (∀ T : Finset (HeightOneSpectrum (𝓞 K)),
      (∀ v ∈ T, (∃ p : ℕ, p.Prime ∧ p ∉ Ps ∧ (p : 𝓞 K) ∈ v.asIdeal) ∧
        ∃ w : HeightOneSpectrum (𝓞 SampleDomain), w.asIdeal.LiesOver v.asIdeal ∧ ∃ σ ∈ H,
          σ ∈ Ideal.inertia (SampleDomain ≃ₐ[ℚ] SampleDomain) w.asIdeal ∧ σ ∉ K.fixingSubgroup) →
      ∑ v ∈ T, Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ (Module.finrank ℚ K : ℝ) * Θ) →
    ∃ K1 : IntermediateField ℚ K, Module.finrank K1 K ≤ μ ∧
      normalizedLogDiscriminant K1 ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p ∧
      normalizedLogDiscriminant K ≤ (Module.finrank ℚ K : ℝ) * ∑ p ∈ Ps, Real.log p + μ * Θ

def HasSmallDiscriminantField {a n : ℕ} (x : Fin a → AlgNumbers) (y : Fin n → AlgNumbers) (c : ℕ) (hKPow E : ℝ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (φ : K →+* AlgNumbers) (x' : Fin a → K) (y' : Fin n → K)
    (K1 : IntermediateField ℚ K), (∀ i, φ (x' i) = x i) ∧ (∀ i, φ (y' i) = y i) ∧
      Module.finrank ℚ K ≤ c * degree4 (Sum.elim x y) ∧ Module.finrank K1 K ≤ c ∧ normalizedLogDiscriminant K1 ≤ hKPow ∧
      normalizedLogDiscriminant K ≤ E ∧ BadPrimeLogBound K y' E ∧ ∀ l, affineHeight2 (x l) ≤ E ∨
        ∃ lam : K, lam ≠ 0 ∧ lam ≠ 1 ∧ ModularFiniteness.S.jInvariantLegendre lam = x' l ∧ BadPrimeLogBound K ![lam, 1 - lam] E

def hRate2 : Prop :=
  ∀ a n μ : ℕ, ∃ c : ℕ, ∀ scale24 : ℕ, 1024 ≤ scale24 → ∃ M : ℕ, ∀ (hPowLe14 IsGoodPrime heightH nDeg : ℕ) (x : Fin a → AlgNumbers)
    (y : Fin n → AlgNumbers) (A : Fin n → Fin n → ℤ) (Y : ℝ), arithmeticSubgroup y → 1 ≤ hPowLe14 → 1 ≤ IsGoodPrime → M ≤ heightH → (M : ℝ) ≤ Y →
    noSmallOrthogonalVector y (hPowLe14 ^ (n * n)) → noSmallOrthogonalVector (scale2 A y) (IsGoodPrime ^ (n * n)) → (fixedConjugateOrbit x y (scale2 A y) Y).ncard ≤ μ →
    (∀ l, affineHeight2 (x l) ≤ Y ∨ (¬ IsCM2 (x l) ∧ ∃ l' N, heightH ≤ N ∧ N ≤ nDeg ∧ IsModularRelated N (x l) (x l'))) →
      HasSmallDiscriminantField x y c (((degree4 (Sum.elim x y) : ℝ) + 2) ^ c * (Y + totalAffineHeight (scale2 A y) / IsGoodPrime + nDeg + 1))
        (((degree4 (Sum.elim x y) : ℝ) + 2) ^ c * (Y + totalAffineHeight (scale2 A y) / IsGoodPrime + nDeg + 1) +
          c * (totalAffineHeight x + totalAffineHeight y) * (1 / hPowLe14 + 1 / scale24 + (heightH : ℝ) ^ (-(1 / 6 : ℝ))))

def HeightsSuperpolynomial {a n : ℕ} (x : ℕ → Fin a → AlgNumbers) (y : ℕ → Fin n → AlgNumbers) : Prop :=
  ∀ j : ℕ, ∀ᶠ m in hyp, (hTwoLeX2 x y m : ℝ) ^ j < bracket_h_e_self x y m

def HasEffectiveFieldBound {a n : ℕ} (x : ℕ → Fin a → AlgNumbers) (y : ℕ → Fin n → AlgNumbers) : Prop :=
  ∃ c : ℕ, ∀ ε : ℝ, 0 < ε → ∀ j : ℕ, ∀ᶠ m in hyp,
    HasSmallDiscriminantField (x m) (y m) c (bracket_h_e_self x y m / (hTwoLeX2 x y m : ℝ) ^ j) (ε * bracket_h_e_self x y m)

def hKPow : Prop :=
  ExistsUniformConstants → ∀ (a n : ℕ) (x : ℕ → Fin a → AlgNumbers) (y : ℕ → Fin n → AlgNumbers), IsMinimalCounterexample x y → HeightsSuperpolynomial x y → HasEffectiveFieldBound x y
def EuclideanPlane : Prop :=
  RelativeUnitEquationBound → ∀ (a n : ℕ) (x : ℕ → Fin a → AlgNumbers) (y : ℕ → Fin n → AlgNumbers), IsMinimalCounterexample x y → HeightsSuperpolynomial x y → HasEffectiveFieldBound x y → False

def ConjugateFieldBoundStep : Prop := Base → ModularRelationAxioms → ModularHeightBounds → JInvariantProperties → hLambdaBounds → DiscriminantFromInertia → hRate2
def FieldBoundsStep : Prop := Base → ModularHeightBounds → ConjugationEstimates → hRate2 → BoundedInvariantCount → hKPow
def HeightContradictionStep : Prop := Base → ModularHeightBounds → hCubeMul → EuclideanPlane

theorem frame_comparison (u0 : UniformConstantsImplication) (m1 : hSqLeCube) (finiteness_branch_of_auxiliary_results : FieldEmbeddingTransfer) (slotLabels : DiagonalAbsoluteValueEstimates) (e1 : hKPow) (e2 : EuclideanPlane) (h : RelativeUnitEquationBound) (s : ℕ) :
    ∀ a n, a + n = s → DefectBoundInDimension a n := by
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a n hs x y hy h0 h1
    by_contra hc
    have hb : IsMinimalCounterexample x y := m1 a n x y (fun a' n' hlt => ih _ (hs ▸ hlt) a' n' rfl) hy h0 h1
      ((Ultrafilter.eventually_not.2 hc).mono fun m hm => Nat.lt_of_not_le hm)
    by_cases hPolyBounded : ∃ j : ℕ, ∀ᶠ m in hyp, bracket_h_e_self x y m ≤ (hTwoLeX2 x y m : ℝ) ^ j
    · exact slotLabels a n x y hb (finiteness_branch_of_auxiliary_results (u0 h) a n x y hb hPolyBounded)
    · have hl : HeightsSuperpolynomial x y := fun j =>
        (Ultrafilter.eventually_not.2 fun hj => hPolyBounded ⟨j, hj⟩).mono fun m hm => lt_of_not_ge hm
      exact e2 h a n x y hb hl (e1 (u0 h) a n x y hb hl)

def DefectInequality : Prop :=
  ∀ (α ι : Type) [Fintype α] [Fintype ι] (x : ℕ → α → AlgNumbers) (y : ℕ → ι → AlgNumbers), (∀ m, arithmeticSubgroup (y m)) →
    ∀ᶠ m in hyp, latticeRank (relationLattice (hcLe2 (x m))) + latticeRank (logBalancedWordCount (y m)) ≤
      latticeRank (eventualCmLattice fun m => hcLe2 (x m)) + latticeRank (eventualRelationLattice y) + rangeTrDeg ℚ (intStep (prob x y))

def DefectWithIndependentParams : Prop :=
  ∀ (α ι κ : Type) [Fintype α] [Fintype ι] [Fintype κ] (x : ℕ → α → ℂ) (y : ℕ → ι → ℂ) (T : ℕ → κ → ℂ),
    (∀ m, arithmeticSubgroup (y m)) → (∀ᶠ m in hyp, AlgebraicIndependent ℚ (T m)) → ∀ᶠ m in hyp,
      latticeRank (relationLattice (x m)) + latticeRank (logBalancedWordCount (y m)) + Fintype.card κ ≤
        latticeRank (eventualCmLattice x) + latticeRank (eventualRelationLattice y) + rangeTrDeg ℚ (Sum.elim (intStep (prob x y)) (intStep T))

def hOneLe11 : Prop :=
  ∀ (a n : ℕ) (q : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n q → ∀ P ∈ complexZeroLocus q,
    (∀ F : MvPolynomial (Fin (a + n)) AlgNumbers, MvPolynomial.aeval P F = 0 →
      MvPolynomial.map (algebraMap AlgNumbers ℂ) F ∈ q) →
      arithmeticSubgroup (rightCoords P) ∧ sectionMassDefect a n q = (a : ℤ) + n - latticeRank (relationLattice (leftCoords P)) - latticeRank (logBalancedWordCount (rightCoords P)) - ModularFiniteness.quotientTranscendenceDegree q

def ModularRelationFromDefectDrop : Prop :=
  ∀ (a n : ℕ) (p : Ideal (MvPolynomial (Fin (a + n)) ℂ)), Sub a n p →
    ∃ S : Finset (MvPolynomial (Fin (a + n)) ℂ), (∀ F ∈ S, F ∉ p) ∧
      ∀ q, Sub a n q → p ≤ q → sectionMassDefect a n q < sectionMassDefect a n p → ∃ F ∈ S, F ∈ q

def DefectInequalityStep : Prop := Base → hNPos4 → ModularRelationAxioms → (∀ a n, DefectBoundInDimension a n) → DefectInequality
def IndependentDefectStep : Prop := Base → hNPos4 → ModularRelationAxioms → ExistsFrobFrameOperator → DefectInequality → DefectWithIndependentParams
def DefectFormulaStep : Prop := Base → hNPos4 → ModularRelationAxioms → ExistsFrobFrameOperator → hOneLe11
def DefectDropStep : Prop := Base → hNPos4 → ModularRelationAxioms → ExistsFrobFrameOperator → hOneLe11 → DefectWithIndependentParams → ModularRelationFromDefectDrop
def FiniteCoverStep2 : Prop := (RelativeUnitEquationBound → ModularRelationFromDefectDrop) → FiniteCoverBelowDefect
def MinimalPrimesFinitenessStep : Prop := FiniteCoverBelowDefect → OptimalSubgroupDescent

theorem cases_of_input_bound (b : Base) (n1 : hNPos4) (neg_one_zpow_mul_self3 : ModularRelationAxioms) (phi : ExistsFrobFrameOperator) (hSubLe7 : TranscendenceDegreeStep) (hPeriod2 : HeightBoundStep) (u0 : UnitEquationStep)
    (mul_mul_of_mul_eq : DifferentialAxStep) (exists_phi : AnalyticAxStep) (arithmetic_action_preserves_curve : CurveRealizationStep) (wz : GenericSpecializationStep2) (m1 : CounterexampleSetupStep) (rho_inv_mul_rho : CounterexampleStabilityStep) (base_ad_cube_mul_vec : MonomialRelationStep)
    (c1 : ParameterizationStep) (c2 : PowerSeriesLimitStep) (finiteness_branch_of_auxiliary_results : LimitConstructionStep) (slotLabels : LimitContradictionStep) (hSlotCompat : ModularFiniteness.PointCountReduction.atypicalPointCount) (deriveFromBase : MultiplicativeModelStep) (hChartAdmits : ChartExistenceStep)
    (hChartSections : ConjugateClusteringStep) (hTorsionBounds : StabilizerCountStep) (hFirstCond : JInvariantProperties) (hSum8 : hLambdaBounds) (hAux12 : DiscriminantFromInertia) (hScaledG : ConjugateFieldBoundStep) (e1 : FieldBoundsStep) (e2 : HeightContradictionStep)
    (hK6 : DefectInequalityStep) (hcAux7 : IndependentDefectStep) (g1 : DefectFormulaStep) (weight_one : DefectDropStep) (assemble4 : FiniteCoverStep2) (opt : MinimalPrimesFinitenessStep) : FiniteCoverBelowDefect ∧ OptimalSubgroupDescent := by
  have hBCondition := hSubLe7 b
  have hPhiCondition := hPeriod2 b neg_one_zpow_mul_self3 phi
  have hPhi7 := exists_phi b (mul_mul_of_mul_eq b)
  have hZResult := wz b n1 neg_one_zpow_mul_self3 phi hPhi7 (arithmetic_action_preserves_curve b)
  have hM2 := rho_inv_mul_rho b n1 neg_one_zpow_mul_self3 hBCondition
  have hM3 := base_ad_cube_mul_vec b n1 hBCondition
  have hCombinedBound := hTorsionBounds b hM3 (hChartSections b neg_one_zpow_mul_self3 (hChartAdmits b n1 neg_one_zpow_mul_self3 hBCondition hPhiCondition phi hZResult hM2 (deriveFromBase b neg_one_zpow_mul_self3 phi)))
  have hO : RelativeUnitEquationBound → ModularRelationFromDefectDrop := fun h => weight_one b n1 neg_one_zpow_mul_self3 phi (g1 b n1 neg_one_zpow_mul_self3 phi) (hcAux7 b n1 neg_one_zpow_mul_self3 phi (hK6 b n1 neg_one_zpow_mul_self3
    fun a n => frame_comparison (u0 b) (m1 b n1 neg_one_zpow_mul_self3) (finiteness_branch_of_auxiliary_results b n1 neg_one_zpow_mul_self3 hPhiCondition hM2 (c1 b neg_one_zpow_mul_self3) (c2 b n1 neg_one_zpow_mul_self3 phi hPhi7) hSlotCompat)
      (slotLabels b n1 neg_one_zpow_mul_self3 hBCondition phi hM2 hZResult) (e1 b hPhiCondition hM2 (hScaledG b neg_one_zpow_mul_self3 hPhiCondition hFirstCond hSum8 hAux12) hCombinedBound) (e2 b hPhiCondition hM3) h _ a n rfl))
  exact ⟨assemble4 hO, opt (assemble4 hO)⟩

end

end ModularZilberPink
