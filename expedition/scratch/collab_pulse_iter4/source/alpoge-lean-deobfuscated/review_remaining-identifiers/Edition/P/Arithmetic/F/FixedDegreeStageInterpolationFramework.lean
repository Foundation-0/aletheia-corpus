/- Reading edition
Defines stage matrices, coefficient selection conditions, filtration estimates and the
implications connecting local interpolation, bounded inverses and global stage bounds for
Witt polynomials.
-/

import P.Arithmetic.S.StageChainsAndWittSegmentTransfer

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.SplitGadget (UniformCoordPolynomial evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

def StageCriterionFromGenerators : Prop := ∀ (K S φ : Type) [Field K] [CommRing S] [Algebra K S] (𝒪 𝓡 : Submodule K S)
  (𝓕 : ℕ → φ → Submodule K S) (len : ℕ) (G : ℕ → Set S), (1 : S) ∈ 𝒪 →
  (∀ a < len, ∀ y ∈ G a, y ∈ 𝒪 ∧ ∀ f, y ∈ 𝓕 a f ⊔ (Submodule.span K (⋃ b < a, G b) ⊔ 𝓡) * 𝒪) →
  (1 : S) ∈ (Submodule.span K (⋃ b < len, G b) ⊔ 𝓡) * 𝒪 → HasStageChain 𝒪 𝓡 𝓕 len

def WeightBoundOfSlotDegreeSum : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι : Type) [Field K] [Fintype ι] [DecidableEq ι]
  (P : UniformCoordPolynomial K (m + 1) ι) (d : ℕ), (∀ b ∈ P.support, ∑ l, slotDegree p b l ≤ d * p ^ m) → P ∈ weightAtMost p _ K 1 d

def UnitWeightSlotDegreeFormula : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι]
  (I : WittMultiIndex fun _ : ι => m + 1), indexWeight p 1 I = (∑ l, slotDegree p I l : ℕ) / (p : ℝ) ^ m

def RescalingFormulaBoundMono : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι : Type) [Field K] [Fintype ι]
  (Q : UniformCoordPolynomial K (m + 1) ι) (D k k' : ℕ) (e : ι → ℤ) (ε N : ℕ), k ≤ k' → HasWeightedRescaling p m K Q D k e ε N →
    HasWeightedRescaling p m K Q D k' e ε N

def SegmentCoefficientFiltrationBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c d : ℕ) (K S ι κ η : Type) [Field K] [CharP K p] [CommRing S]
  [Algebra K S] [Fintype κ] (x : CoordinateFamily p ι S) (ν : Matrix ι κ (WittVector p S)) (w : η → WittVector p S)
  (Q : UniformCoordPolynomial K (m + 1) ι) (I : WittMultiIndex fun _ : κ => m + 1), Q ∈ weightAtMost p _ K 1 d → (∀ l, WittWeightBound p K (m + 1) w c (x l)) →
  (∀ l k, WittWeightBound p K (m + 1) w c (ν l k)) → (segmentPoint p m x ν Q).coeff I ∈ evalSpace p K (m + 1) w (c * d : ℕ)

def FilteredSpanReindexMono : Prop := ∀ (p : ℕ) [Fact p.Prime] (K S κ κ' : Type) [Field K] [CommRing S] [Algebra K S]
  (n k k' : ℕ) (r : CoordinateFamily p κ S) (e : κ' → κ), k ≤ k' → positiveFilteredSpan p K n k (r ∘ e) ≤ positiveFilteredSpan p K n k' r


structure Wiring.StageHypotheses {s r : ℕ} {φ : Type} (P : Wiring s r φ) (p : ℕ) [Fact p.Prime] (m D W T θ B e t g : ℕ)
    (K S η : Type) [Field K] [CharP K p] [Field S] [Algebra K S]
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : UniformCoordPolynomial K (m + 1) (Fin s ⊕ Fin r))
    (z : SystemData2 s r φ (WittVector p S)) (w : η → WittVector p S) : Prop where
  shapeSpec : P.CutParameters W T θ g
  degree_lt : D + 1 ≤ T
  exists_bounded_coeffs_det_ne_zero : 2 * (s + r) ^ 2 * (D + 1) < B
  size : m + s + r + W + T + B + t ≤ g
  hgLtP : g < p
  equations : ∀ i, (ρ i).totalDegree ≤ g
  modelData4 : IsWeightedWittAuxiliary p m K ρ D W θ Q
  thetaCompat : JacobianMultipleInThickening p m ρ θ g Q
  slotBound : Preliminaries6 p m B (T - 1) Q
  admissibleScale_weightTarget : P.AdmissibleScale z D W T e t
  units : P.HoldsOnWiringData z (isBoundedUnit p m K w g)
  terminalReduction : isBoundedUnit p m K w g (evalWittPolynomial p K z.x (jacobian5 ρ))
  elements : P.allEntriesSatisfy z (WittWeightBound p K (m + 1) w g)

namespace Wiring
variable {s r : ℕ} {φ R : Type} [CommRing R] (P : Wiring s r φ) (z : SystemData2 s r φ R)
def auxiliary (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l k => z.x l * P.eventual_base_mem z j l k
def chart2 (j : Fin (s + 1)) (f : φ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l i =>
  z.x l * (z.y j f (some l, i) + ((P.shape f).e l : R) * z.y j f (none, i) * Ring.inverse (z.u (P.shape f).real))
def IsStageIndex (p m T j : ℕ) (I : WittMultiIndex fun _ : Fin (s + r) => m + 1) : Prop :=
  (∃ k, T * p ^ m ≤ slotDegree p I k) ∨
  ∑ k : Fin (s + r) with j ≤ k.val, slotDegree p I k + P.y j * p ^ m < (s + r - j) * T * p ^ m ∨
  ∑ k, P.σ j k * slotDegree p I k + Finset.univ.sup (P.σ j) * p ^ m ≤ P.G j * p ^ m
end Wiring

def stageSpace {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m Γ T θ' j : ℕ) {K S : Type} [Field K] [CommRing S]
    [Algebra K S] (P : Wiring s r φ) (z : SystemData2 s r φ (WittVector p S)) (Q : UniformCoordPolynomial K (m + 1) (Fin s ⊕ Fin r)) :
    Set S :=
  {c | ∃ I, index p m Γ I < (θ' + 1) * p ^ m ∧ P.IsStageIndex p m T j I ∧ (segmentPoint p m z.x (P.auxiliary z j) Q).coeff I = c}

def differenceEquationSpan {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m k : ℕ) {K S : Type} [Field K] [CommRing S]
    [Algebra K S] (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (z : SystemData2 s r φ (WittVector p S)) :
    Submodule K S :=
  positiveFilteredSpan p K (m + 1) k (differenceChartEquations (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)

def stageWeightParameter (m D n : ℕ) : ℕ := 2 * m * ((n - 1) * (D + 1) + 3) + 2
def stageThresholdBound (m D n : ℕ) : ℕ := stageWeightParameter m D n * ((n - 1) * (D + 1) + 1)


def TerminalStageCoefficientBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : Wiring s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : UniformCoordPolynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : SystemData2 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (I : WittMultiIndex fun _ : Fin (s + r) => m + 1),
  P.StageHypotheses p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  ActiveKeysBounded p m Γ θ' z.x Q 𝔅 → index p m Γ I < (θ' + 1) * p ^ m →
  ∑ i : Fin (s + r) with s ≤ i.val, slotDegree p I i + P.y s * p ^ m < r * T * p ^ m →
  (segmentPoint p m z.x (P.auxiliary z s) Q).coeff I ∈
    (𝔅 ⊔ differenceEquationSpan p m k ρ z) * evalSpace p K (m + 1) w ((2 * g + k + 2) ^ 10 : ℕ)

def LocalChartCoefficientBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : Wiring s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : UniformCoordPolynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : SystemData2 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1)) (f : φ) (I : WittMultiIndex fun _ : Fin (s + r) => m + 1),
  P.StageHypotheses p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  ActiveKeysBounded p m Γ θ' z.x Q 𝔅 → index p m Γ I < (θ' + 1) * p ^ m →
  (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).kindExponent D W * p ^ m) * (segmentPoint p m z.x (P.chart2 z j f) Q).coeff I ∈
    Submodule.span K {(∏ l, (z.x l).coeff 0) ^ (D * p ^ m)} *
      evalSpace p K (m + 1) (P.variableAssignment z (some j) f) ((k + 2) ^ 10 : ℕ) ⊔
    𝔅 * evalSpace p K (m + 1) w ((g + k + 2) ^ 10 : ℕ)

def ChartTailDegreeBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : Wiring s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : UniformCoordPolynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : SystemData2 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1)) (f : φ),
  P.StageHypotheses p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  ActiveKeysBounded p m Γ θ' z.x Q 𝔅 → (∀ I : WittMultiIndex fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, slotDegree p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (segmentPoint p m z.x (P.auxiliary z j) Q).coeff I ∈ 𝔅) →
  ∀ I : WittMultiIndex fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, slotDegree p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (segmentPoint p m z.x (P.chart2 z j f) Q).coeff I ∈ 𝔅 * evalSpace p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)

def StageBetaCoefficientBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : Wiring s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : UniformCoordPolynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : SystemData2 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1)) (f : φ) (I : WittMultiIndex fun _ : Fin (s + r) => m + 1),
  P.StageHypotheses p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  ActiveKeysBounded p m Γ θ' z.x Q 𝔅 → (∀ I' : WittMultiIndex fun _ : Fin (s + r) => m + 1, index p m Γ I' < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, slotDegree p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (segmentPoint p m z.x (P.auxiliary z j) Q).coeff I' ∈ 𝔅) →
  index p m Γ I < (θ' + 1) * p ^ m → (∀ i, slotDegree p I i ≤ T * p ^ m) →
  ∑ i, P.σ j i * slotDegree p I i + Finset.univ.sup (P.σ j) * p ^ m ≤ P.G j * p ^ m →
  (segmentPoint p m z.x (P.auxiliary z j) Q).coeff I ∈
    Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
      evalSpace p K (m + 1) (P.variableAssignment z (some j) f) (2 * (g + k + 2) ^ 10 : ℕ) ⊔
    𝔅 * evalSpace p K (m + 1) w (2 * (g + k + 2) ^ 10 : ℕ)


def BoundedStageMatrixInverse : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : Wiring s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : UniformCoordPolynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : SystemData2 s r φ (WittVector p S)) (w : η → WittVector p S) (j : Fin (s + 1)), P.StageHypotheses p m D W T θ B e t g K S η ρ Q z w →
  ∃ M : Matrix (Fin (s + r)) (Fin s ⊕ Fin r) (WittVector p S), M * P.auxiliary z j = 1 ∧ P.auxiliary z j * M = 1 ∧
    ∀ i l, WittWeightBound p K (m + 1) w ((g + 2) ^ 3 : ℕ) (M i l)

def StageTailBoundFromNext : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : Wiring s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : UniformCoordPolynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : SystemData2 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : ℕ), P.StageHypotheses p m D W T θ B e t g K S η ρ Q z w →
  2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k → P.j₁ ≤ j → j < s →
  stageSpace p m Γ T θ' (j + 1) P z Q ⊆ (𝔅 : Set S) →
  ∀ I : WittMultiIndex fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j ≤ i.val, slotDegree p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (segmentPoint p m z.x (P.auxiliary z j) Q).coeff I ∈ 𝔅 * evalSpace p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)

def ActiveKeysFromInitialStage : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : Wiring s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : UniformCoordPolynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : SystemData2 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S), P.StageHypotheses p m D W T θ B e t g K S η ρ Q z w →
  Γ = stageWeightParameter m D (s + r) → θ' ≤ stageThresholdBound m D (s + r) → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  stageSpace p m Γ T θ' P.j₁ P z Q ⊆ (𝔅 : Set S) →
  ActiveKeysBounded p m Γ (θ' + 1) z.x Q (𝔅 * evalSpace p K (m + 1) w ((g + k + 2) ^ 5 : ℕ))

def RowInterpolation : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : Wiring s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : UniformCoordPolynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : SystemData2 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔄 : Submodule K S) (j : Fin (s + 1)) (f : φ), P.StageHypotheses p m D W T θ B e t g K S η ρ Q z w →
  2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k → ActiveKeysBounded p m Γ θ' z.x Q (𝔄 * evalSpace p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)) →
  P.j₁ ≤ j.val → (∀ j' : ℕ, j.val < j' → j' ≤ s → stageSpace p m Γ T θ' j' P z Q ⊆ (𝔄 : Set S)) →
  stageSpace p m Γ T θ' j P z Q ⊆ ((Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
      evalSpace p K (m + 1) (P.variableAssignment z (some j) f) ((2 * g + k + 2) ^ 11 : ℕ) ⊔
    (𝔄 ⊔ differenceEquationSpan p m k ρ z) * evalSpace p K (m + 1) w ((2 * g + k + 2) ^ 11 : ℕ) : Submodule K S) : Set S)

def GlobalStageBound (G : ℕ → ℕ → ℕ) : Prop := ∀ m D : ℕ, ∃ e ≤ G m (D + 1), ∀ (p : ℕ) [Fact p.Prime] (W T θ B t g k : ℕ)
  (K S η : Type) [Field K] [CharP K p] [Infinite K] [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : Wiring s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : UniformCoordPolynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : SystemData2 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S), P.StageHypotheses p m D W T θ B e t g K S η ρ Q z w →
  G m (D + 1) ≤ g → (g + 2) ^ 4 ≤ k → ActiveKeysBounded p m (stageWeightParameter m D (s + r)) (stageThresholdBound m D (s + r) + 1) z.x Q 𝔅 →
  (∀ f, (z.x P.l₁).coeff 0 ^ (e * p ^ m) ∈ Submodule.span K {(z.β none f).coeff 0 ^ p ^ m} *
      evalSpace p K (m + 1) (P.variableAssignment z none f) k ⊔ 𝔅 * evalSpace p K (m + 1) w k) ∧
    ∃ y ∈ evalSpace p K (m + 1) w k, (z.x P.l₁).coeff 0 ^ (e * p ^ m) * y = 1

def TerminalStageBoundReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → TangentSubstitutionFiltration → WeightBoundRelaxation → WeightBoundOfSlotDegreeSum → FilteredSpanReindexMono → TerminalStageCoefficientBound
def LocalStageCoefficientBound : Prop := PeriodRepresentation.weightedSpanLawsStatement → RescaledChartFiltration → RescalingFormulaBoundMono → WeightBoundOfSlotDegreeSum → LocalChartCoefficientBound
def ChartTailBoundReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → LinearSubstitutionCoeffFormula → SegmentBlockMatrixTransfer → ChartTailDegreeBound
def StageBetaBoundReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → LinearSubstitutionCoeffFormula → HighDegreeCoeffFiltration → TriangularPivotFiltration → WeightBoundOfSlotDegreeSum →
  LocalChartCoefficientBound → ChartTailDegreeBound → StageBetaCoefficientBound
def StageInverseReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → BoundedStageMatrixInverse
def StageTailBoundReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → LinearSubstitutionCoeffFormula → SegmentBlockMatrixTransfer → BoundedStageMatrixInverse → StageTailBoundFromNext
def ActiveKeyBoundReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → LinearSubstitutionCoeffFormula → IdentitySegmentEqualsShift → WeightBoundOfSlotDegreeSum → BoundedStageMatrixInverse → ActiveKeysFromInitialStage
def RowInterpolationReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → HighDegreeCoeffFiltration → WeightBoundOfSlotDegreeSum → TerminalStageCoefficientBound → StageBetaCoefficientBound → StageTailBoundFromNext →
  RowInterpolation
def GlobalStageEstimate : Prop := PeriodRepresentation.weightedSpanLawsStatement → UnitWeightSlotDegreeFormula → ∀ G, LayeredLineFamily G → GlobalStageBound G
def StageSequenceBound : Prop := StageCriterionFromGenerators → PeriodRepresentation.weightedSpanLawsStatement → WeightBoundOfSlotDegreeSum → SegmentCoefficientFiltrationBound → FilteredSpanReindexMono →
  UnitWeightSlotDegreeFormula → RowInterpolation → ActiveKeysFromInitialStage → ∀ G, GlobalStageBound G → StageChainWittFiltration G

end ArithmeticCore.FixedDegree2
