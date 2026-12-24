/- Reading edition
Defines weighted Witt coefficient estimates, stage matrices and interpolation conditions,
and states reductions connecting local chart bounds to global stage estimates.
-/

import P.Arithmetic.W.WittDirectionalAndRescalingReductions
import P.Arithmetic.W.WittSubstitutionFiltrationLemmas

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial squareThickening)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)
open Fintype (card)

section Defs
variable (p : ℕ) [Fact p.Prime] (m : ℕ)

def perturbedWittFamily {S σ ν : Type} [CommRing S] (x : CoordinateFamily p (σ ⊕ ν) S)
    (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) :
    CoordinateFamily p (σ ⊕ ν) (CoordPolynomial S fun _ : σ ⊕ ν => m + 1) :=
  fun l => WittVector.map C (x l) +
    eval₂Hom (WittVector.map C) (wittVariables p (fun _ : σ ⊕ ν => m + 1) S) (g l)

def highIndexIdeal2 (Γ T : ℕ) (κ S : Type) [CommRing S] : Ideal (CoordPolynomial S fun _ : κ => m + 1) where
  carrier := {P | ∀ a ∈ P.support, T < index p m Γ a}
  zero_mem' := by simp
  add_mem' := by
    classical
    intro P Q hP hQ a ha
    rcases Finset.mem_union.1 (support_add ha) with h | h
    · exact hP a h
    · exact hQ a h
  smul_mem' := by
    classical
    intro c P hP a ha
    rw [smul_eq_mul] at ha
    obtain ⟨b, -, a', ha', rfl⟩ := Finset.mem_add.1 (support_mul c P ha)
    exact (hP a' ha').trans_le (by unfold index; rw [map_add]; exact Nat.le_add_left _ _)
end Defs

def PerturbedEquationCongruence : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (M : WittCoordinatePolynomial K (m + 1) ν), 2 * m + 2 ≤ Γ →
  IsBoundedTruncatedInverse p m K w ((c + k + 2) ^ 4) T (translatedWittCoordinates p ρ x) g →
    ev K _ (fun i => evalWittPolynomial p K (perturbedWittFamily p m x g) (ρ i)) M -
        ev K _ (fun i => WittVector.map C (evalWittPolynomial p K x (ρ i)) +
          wittVariables p (fun _ : σ ⊕ ν => m + 1) S (.inr i)) M ∈ highIndexIdeal2 p m Γ T (σ ⊕ ν) S

def ShiftedCoeffFilteredSpanBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m t k : ℕ) (K S σ ν : Type) [Field K]
  [CharP K p] [CommRing S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν]
  (r : ν → WittVector p S) (M : WittCoordinatePolynomial K (m + 1) ν) (I : WittMultiIndex fun _ : σ ⊕ ν => m + 1),
  M ∈ weightAtLeast p (fun _ : ν => m + 1) K 1 t ⊓ weightAtMost p (fun _ : ν => m + 1) K 1 k →
  ∑ i, slotDegree p I (Sum.inr i) + p ^ m ≤ t * p ^ m →
    (ev K _ (fun i => WittVector.map C (r i) + wittVariables p (fun _ : σ ⊕ ν => m + 1) S (.inr i))
      M).coeff I ∈ positiveFilteredSpan p K (m + 1) k r

def PerturbedEvaluationCoeffBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T : ℕ) (K S σ ν η : Type)
  [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ] [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S)
  (B : WittCoordinatePolynomial K (m + 1) (σ ⊕ ν)) (I : WittMultiIndex fun _ : σ ⊕ ν => m + 1), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → (∀ l, WittWeightBound p K (m + 1) w c (x l)) →
  IsBoundedTruncatedInverse p m K w ((c + k + 2) ^ 4) T (translatedWittCoordinates p ρ x) g → B ∈ weightAtMost p _ K 1 k →
  index p m Γ I ≤ T →
    (ev K _ (perturbedWittFamily p m x g) B).coeff I ∈ evalSpace p K (m + 1) w ((c + k + 2) ^ 5 : ℕ)

def TruncatedJacobianInverseBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m Γ c k T E : ℕ)
  (K S σ ν η : Type) [Field K] [CharP K p] [Field S] [Algebra K S] [Fintype σ] [DecidableEq σ]
  [Fintype ν] [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (x : CoordinateFamily p (σ ⊕ ν) S)
  (g : σ ⊕ ν → MvPolynomial (σ ⊕ ν) (WittVector p S)) (w : η → WittVector p S), 2 * m + 2 ≤ Γ →
  m + Γ + card (σ ⊕ ν) ≤ k → T ≤ 2 * k * p ^ m → E ≤ k → (∀ i, (ρ i).totalDegree ≤ k) →
  (∀ l, WittWeightBound p K (m + 1) w c (x l)) → isBoundedUnit p m K w c (evalWittPolynomial p K x (jacobianDet9 ρ)) →
  IsBoundedTruncatedInverse p m K w ((c + k + 2) ^ 4) T (translatedWittCoordinates p ρ x) g →
    ∃ V : CoordPolynomial S fun _ : σ ⊕ ν => m + 1,
      (∀ I, index p m Γ I ≤ T →
        V.coeff I ∈ evalSpace p K (m + 1) w ((c + k + 1) * (c + k + 2) ^ 5 : ℕ)) ∧
      V * (evalWittPolynomial p K (perturbedWittFamily p m x g) (jacobianDet9 ρ)).coeff 0 ^ (E * p ^ m) - 1 ∈
        highIndexIdeal2 p m Γ T (σ ⊕ ν) S

def PerturbedEquationReduction : Prop := WittFiltrationCriterion → PerturbedEquationCongruence
def PerturbedEvaluationReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → WittFiltrationCriterion → PerturbedEvaluationCoeffBound
def JacobianInverseBoundReduction : Prop :=
  PeriodRepresentation.weightedSpanLawsStatement → WittFiltrationCriterion → TruncatedJacobianInverseBound

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V
open Fintype (card)

def TriangularDiagonalExponentBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N j T y : ℕ)
  (I : WittMultiIndex fun _ : Fin N × Fin N => m + 1), (∀ v ∈ I.support, v.1.1.1 ≤ v.1.1.2) →
  2 * Finsupp.weight (fun q => q.1.2 * p ^ q.1.2) I < p ^ m →
  (∀ i, ∑ k, slotDegree p I (i, k) ≤ T * p ^ m) → (∀ k, ∑ i, slotDegree p I (i, k) ≤ T * p ^ m) →
  (N - j) * T * p ^ m ≤ ∑ i : Fin N with j ≤ i.val, ∑ k, slotDegree p I (i, k) + y * p ^ m →
    ∀ i : Fin N, j ≤ i.val → (T - 2 * y - 1) * p ^ m ≤ I ⟨((i, i), 0), Nat.succ_pos m⟩

def ClearedWittQuotientCoeffBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m σ : ℕ) (K S η : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (w : η → WittVector p S) (o o' : η) (a : WittVector p S),
  (w o).coeff 0 ≠ 0 → a * w o ^ σ = w o' → ∀ j ≤ m,
    (w o).coeff 0 ^ (σ * (j + 1) * p ^ j) * a.coeff j ∈
      PeriodRepresentation.evalSpace p K (m + 1) w (((1 + σ * j) * p ^ j : ℕ) / p ^ m : ℝ)

def ClearedWittMonomialBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m N : ℕ) (K S : Type) [Field K] [CharP K p]
  [Field S] [Algebra K S] (a b : Fin N × Fin N → WittVector p S) (v : WittVector p S)
      (σ : Fin N → ℕ)
  (J : WittMultiIndex fun _ : Fin N × Fin N => m + 1) (E : ℕ), v.coeff 0 ≠ 0 → (∀ q, a q * v ^ σ q.2 = b q) →
  Finsupp.weight (fun q => σ q.1.1.2 * (q.1.2 + 1) * p ^ q.1.2) J ≤ E →
    v.coeff 0 ^ E * ev K _ a (monomial J 1) ∈ PeriodRepresentation.evalSpace p K (m + 1)
      (fun o : Option (Fin N × Fin N) => o.elim v b)
      ((E + Finsupp.weight (fun q => p ^ q.1.2) J : ℕ) / p ^ m : ℝ)

def ClearedMonomialBoundReduction : Prop := ClearedWittQuotientCoeffBound → ClearedWittMonomialBound
def TriangularMonomialBoundReduction : Prop := TriangularDiagonalExponentBound → ClearedWittMonomialBound → TriangularPivotFiltration

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial squareThickening)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

def StageCriterionFromGeneratorSets : Prop := ∀ (K S φ : Type) [Field K] [CommRing S] [Algebra K S]
    (𝒪 𝓡 : Submodule K S)
  (𝓕 : ℕ → φ → Submodule K S) (len : ℕ) (G : ℕ → Set S), (1 : S) ∈ 𝒪 →
  (∀ a < len, G a ⊆ 𝒪 ∧ ∀ f, G a ⊆ 𝓕 a f ⊔ (Submodule.span K (⋃ b < a, G b) ⊔ 𝓡) * 𝒪) →
  (1 : S) ∈ (Submodule.span K (⋃ b < len, G b) ⊔ 𝓡) * 𝒪 → HasStageChain 𝒪 𝓡 𝓕 len

def WeightBoundRelaxation : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K σ ν : Type) [Field K] [CharP K p]
    [Fintype ν]
  [DecidableEq ν] (ρ : ν → MvPolynomial (σ ⊕ ν) (WittVector p K)) (θ θ' k k' : ℕ)
      (Q : WittCoordinatePolynomial K (m + 1) (σ ⊕ ν)),
  θ' ≤ θ → k ≤ k' → JacobianMultipleInThickening p m ρ θ k Q → JacobianMultipleInThickening p m ρ θ' k' Q

def IdentitySegmentEqualsShift : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K S ι : Type) [Field K] [CommRing S]
    [Algebra K S]
  [Fintype ι] [DecidableEq ι] (x : CoordinateFamily p ι S) (Q : WittCoordinatePolynomial K (m + 1) ι), segmentPoint p m x 1 Q = shift p m x Q

def SegmentBlockMatrixTransfer : Prop := PeriodRepresentation.weightedSpanLawsStatement → LinearSubstitutionCoeffFormula →
    ∀ (p : ℕ) [Fact p.Prime] (m Γ θ c d : ℕ) (K S ι κ η : Type) [Field K] [CharP K p]
  [CommRing S] [Algebra K S] [Fintype κ] [DecidableEq κ] (Q : WittCoordinatePolynomial K (m + 1) ι) (x : CoordinateFamily p ι S)
  (ν : Matrix ι κ (WittVector p S)) (a : Matrix κ κ (WittVector p S)) (A : Finset κ)
  (w : η → WittVector p S)
  (𝔅 : Submodule K S), 2 * m + 2 ≤ Γ → (∀ i k, WittWeightBound p K (m + 1) w c (a i k)) →
  (∀ i k, i ∉ A → k ∈ A → a i k = 0) →
  (∀ I : WittMultiIndex fun _ : κ => m + 1, index p m Γ I < θ * p ^ m → ∑ i ∈ Aᶜ, slotDegree p I i < d →
    (segmentPoint p m x ν Q).coeff I ∈ 𝔅) →
  ∀ I : WittMultiIndex fun _ : κ => m + 1, index p m Γ I < θ * p ^ m → ∑ i ∈ Aᶜ, slotDegree p I i < d →
    (segmentPoint p m x (ν * a) Q).coeff I ∈ 𝔅 * evalSpace p K (m + 1) w (c * θ : ℕ)

end ArithmeticCore.FixedDegree2

end

noncomputable section
namespace ArithmeticCore.FixedDegree2
open MvPolynomial AuxiliaryTheory.CoordinateModels.WittPolynomials ArithmeticCore.V ArithmeticCore.V.FourPointHypotheses
open ArithmeticCore.UniformSelection.WittPolynomialInputs (WittCoordinatePolynomial evalWittPolynomial)
open ArithmeticCore.V.PeriodRepresentation (evalSpace WittWeightBound)

def StageCriterionFromGenerators : Prop := ∀ (K S φ : Type) [Field K] [CommRing S] [Algebra K S]
    (𝒪 𝓡 : Submodule K S)
  (𝓕 : ℕ → φ → Submodule K S) (len : ℕ) (G : ℕ → Set S), (1 : S) ∈ 𝒪 →
  (∀ a < len, ∀ y ∈ G a, y ∈ 𝒪 ∧ ∀ f, y ∈ 𝓕 a f ⊔ (Submodule.span K (⋃ b < a, G b) ⊔ 𝓡) * 𝒪) →
  (1 : S) ∈ (Submodule.span K (⋃ b < len, G b) ⊔ 𝓡) * 𝒪 → HasStageChain 𝒪 𝓡 𝓕 len

def WeightBoundOfSlotDegreeSum : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι : Type) [Field K] [Fintype ι]
    [DecidableEq ι]
  (P : WittCoordinatePolynomial K (m + 1) ι) (d : ℕ), (∀ b ∈ P.support, ∑ l, slotDegree p b l ≤ d * p ^ m) → P ∈ weightAtMost p _ K 1 d

def UnitWeightSlotDegreeFormula : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (ι : Type) [Fintype ι]
    [DecidableEq ι]
  (I : WittMultiIndex fun _ : ι => m + 1), indexWeight p 1 I = (∑ l, slotDegree p I l : ℕ) / (p : ℝ) ^ m

def RescalingFormulaBoundMono : Prop := ∀ (p : ℕ) [Fact p.Prime] (m : ℕ) (K ι : Type) [Field K] [Fintype ι]
  (Q : WittCoordinatePolynomial K (m + 1) ι) (D k k' : ℕ) (e : ι → ℤ) (ε N : ℕ), k ≤ k' → HasWeightedRescaling p m K Q D k e ε N →
    HasWeightedRescaling p m K Q D k' e ε N

def SegmentCoefficientFiltrationBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m c d : ℕ) (K S ι κ η : Type) [Field K]
    [CharP K p] [CommRing S]
  [Algebra K S] [Fintype κ] (x : CoordinateFamily p ι S) (ν : Matrix ι κ (WittVector p S))
      (w : η → WittVector p S)
  (Q : WittCoordinatePolynomial K (m + 1) ι) (I : WittMultiIndex fun _ : κ => m + 1), Q ∈ weightAtMost p _ K 1 d →
      (∀ l, WittWeightBound p K (m + 1) w c (x l)) →
  (∀ l k, WittWeightBound p K (m + 1) w c (ν l k)) →
      (segmentPoint p m x ν Q).coeff I ∈ evalSpace p K (m + 1) w (c * d : ℕ)

def FilteredSpanReindexMono : Prop := ∀ (p : ℕ) [Fact p.Prime] (K S κ κ' : Type) [Field K] [CommRing S]
    [Algebra K S]
  (n k k' : ℕ) (r : CoordinateFamily p κ S) (e : κ' → κ), k ≤ k' → positiveFilteredSpan p K n k (r ∘ e) ≤ positiveFilteredSpan p K n k' r

structure Wiring.StageHypotheses {s r : ℕ} {φ : Type} (P : Wiring s r φ) (p : ℕ) [Fact p.Prime]
    (m D W T θ B e t g : ℕ)
    (K S η : Type) [Field K] [CharP K p] [Field S] [Algebra K S]
    (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : WittCoordinatePolynomial K (m + 1) (Fin s ⊕ Fin r))
    (z : SystemData2 s r φ (WittVector p S)) (w : η → WittVector p S) : Prop where
  cut_parameter_bounds : P.CutParameters W T θ g
  degree_lt : D + 1 ≤ T
  exists_bounded_coeffs_det_ne_zero : 2 * (s + r) ^ 2 * (D + 1) < B
  size : m + s + r + W + T + B + t ≤ g
  genusLt : g < p
  equations : ∀ i, (ρ i).totalDegree ≤ g
  modelData4 : IsWeightedWittAuxiliary p m K ρ D W θ Q
  thetaCompat : JacobianMultipleInThickening p m ρ θ g Q
  coeffBound17 : Preliminaries6 p m B (T - 1) Q
  admissibleScale_weightTarget : P.AdmissibleScale z D W T e t
  units : P.HoldsOnWiringData z (isBoundedUnit p m K w g)
  terminalReduction : isBoundedUnit p m K w g (evalWittPolynomial p K z.x (jacobianDet9 ρ))
  elements : P.allEntriesSatisfy z (WittWeightBound p K (m + 1) w g)

namespace Wiring
variable {s r : ℕ} {φ R : Type} [CommRing R] (P : Wiring s r φ) (z : SystemData2 s r φ R)
def auxiliary (j : ℕ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l k => z.x l * P.eventual_base_mem z j l k
def chart2 (j : Fin (s + 1)) (f : φ) : Matrix (Fin s ⊕ Fin r) (Fin (s + r)) R := fun l i =>
  z.x l * (z.y j f (some l, i) + ((P.shape f).e l : R) * z.y j f (none, i) * Ring.inverse
      (z.u (P.shape f).real))
def IsStageIndex (p m T j : ℕ) (I : WittMultiIndex fun _ : Fin (s + r) => m + 1) : Prop :=
  (∃ k, T * p ^ m ≤ slotDegree p I k) ∨
  ∑ k : Fin (s + r) with j ≤ k.val, slotDegree p I k + P.y j * p ^ m < (s + r - j) * T * p ^ m ∨
  ∑ k, P.σ j k * slotDegree p I k + Finset.univ.sup (P.σ j) * p ^ m ≤ P.G j * p ^ m
end Wiring

def stageSpace {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m Γ T θ' j : ℕ) {K S : Type} [Field K]
    [CommRing S]
    [Algebra K S] (P : Wiring s r φ) (z : SystemData2 s r φ (WittVector p S))
        (Q : WittCoordinatePolynomial K (m + 1) (Fin s ⊕ Fin r)) :
    Set S :=
  {c | ∃ I, index p m Γ I < (θ' + 1) * p ^ m ∧ P.IsStageIndex p m T j I ∧
      (segmentPoint p m z.x (P.auxiliary z j) Q).coeff I = c}

def differenceEquationSpan {s r : ℕ} {φ : Type} (p : ℕ) [Fact p.Prime] (m k : ℕ) {K S : Type} [Field K]
    [CommRing S]
    [Algebra K S] (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K))
        (z : SystemData2 s r φ (WittVector p S)) :
    Submodule K S :=
  positiveFilteredSpan p K (m + 1) k (differenceChartEquations (fun i => (ρ i).map (WittVector.map (algebraMap K S))) z)

def stageWeightParameter (m D n : ℕ) : ℕ := 2 * m * ((n - 1) * (D + 1) + 3) + 2
def stageThresholdBound (m D n : ℕ) : ℕ := stageWeightParameter m D n * ((n - 1) * (D + 1) + 1)

def TerminalStageCoefficientBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : Wiring s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : WittCoordinatePolynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : SystemData2 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S)
  (I : WittMultiIndex fun _ : Fin (s + r) => m + 1),
  P.StageHypotheses p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  ActiveKeysBounded p m Γ θ' z.x Q 𝔅 → index p m Γ I < (θ' + 1) * p ^ m →
  ∑ i : Fin (s + r) with s ≤ i.val, slotDegree p I i + P.y s * p ^ m < r * T * p ^ m →
  (segmentPoint p m z.x (P.auxiliary z s) Q).coeff I ∈
    (𝔅 ⊔ differenceEquationSpan p m k ρ z) * evalSpace p K (m + 1) w ((2 * g + k + 2) ^ 10 : ℕ)

def LocalChartCoefficientBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : Wiring s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : WittCoordinatePolynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : SystemData2 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1))
  (f : φ) (I : WittMultiIndex fun _ : Fin (s + r) => m + 1),
  P.StageHypotheses p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  ActiveKeysBounded p m Γ θ' z.x Q 𝔅 → index p m Γ I < (θ' + 1) * p ^ m →
  (z.u (P.shape f).real).coeff 0 ^ ((P.shape f).sideLength2 D W * p ^ m) *
      (segmentPoint p m z.x (P.chart2 z j f) Q).coeff I ∈
    Submodule.span K {(∏ l, (z.x l).coeff 0) ^ (D * p ^ m)} *
      evalSpace p K (m + 1) (P.variableAssignment z (some j) f) ((k + 2) ^ 10 : ℕ) ⊔
    𝔅 * evalSpace p K (m + 1) w ((g + k + 2) ^ 10 : ℕ)

def ChartTailDegreeBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : Wiring s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : WittCoordinatePolynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : SystemData2 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1))
  (f : φ),
  P.StageHypotheses p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  ActiveKeysBounded p m Γ θ' z.x Q 𝔅 → (∀ I : WittMultiIndex fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, slotDegree p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (segmentPoint p m z.x (P.auxiliary z j) Q).coeff I ∈ 𝔅) →
  ∀ I : WittMultiIndex fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, slotDegree p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (segmentPoint p m z.x (P.chart2 z j f) Q).coeff I ∈ 𝔅 * evalSpace p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)

def StageBetaCoefficientBound : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : Wiring s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : WittCoordinatePolynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : SystemData2 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : Fin (s + 1))
  (f : φ) (I : WittMultiIndex fun _ : Fin (s + r) => m + 1),
  P.StageHypotheses p m D W T θ B e t g K S η ρ Q z w → 2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  ActiveKeysBounded p m Γ θ' z.x Q 𝔅 → (∀ I' : WittMultiIndex fun _ : Fin (s + r) => m + 1,
          index p m Γ I' < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j.val ≤ i.val, slotDegree p I' i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (segmentPoint p m z.x (P.auxiliary z j) Q).coeff I' ∈ 𝔅) →
  index p m Γ I < (θ' + 1) * p ^ m → (∀ i, slotDegree p I i ≤ T * p ^ m) →
  ∑ i, P.σ j i * slotDegree p I i + Finset.univ.sup (P.σ j) * p ^ m ≤ P.G j * p ^ m →
  (segmentPoint p m z.x (P.auxiliary z j) Q).coeff I ∈
    Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
      evalSpace p K (m + 1) (P.variableAssignment z (some j) f) (2 * (g + k + 2) ^ 10 : ℕ) ⊔
    𝔅 * evalSpace p K (m + 1) w (2 * (g + k + 2) ^ 10 : ℕ)

def BoundedStageMatrixInverse : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g : ℕ) (K S η : Type) [Field K]
    [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : Wiring s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : WittCoordinatePolynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : SystemData2 s r φ (WittVector p S)) (w : η → WittVector p S) (j : Fin (s + 1)),
      P.StageHypotheses p m D W T θ B e t g K S η ρ Q z w →
  ∃ M : Matrix (Fin (s + r)) (Fin s ⊕ Fin r) (WittVector p S), M * P.auxiliary z j = 1 ∧
      P.auxiliary z j * M = 1 ∧
    ∀ i l, WittWeightBound p K (m + 1) w ((g + 2) ^ 3 : ℕ) (M i l)

def StageTailBoundFromNext : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : Wiring s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : WittCoordinatePolynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : SystemData2 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S) (j : ℕ),
      P.StageHypotheses p m D W T θ B e t g K S η ρ Q z w →
  2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k → P.j₁ ≤ j → j < s →
  stageSpace p m Γ T θ' (j + 1) P z Q ⊆ (𝔅 : Set S) →
  ∀ I : WittMultiIndex fun _ : Fin (s + r) => m + 1, index p m Γ I < (θ' + 1) * p ^ m →
    ∑ i : Fin (s + r) with j ≤ i.val, slotDegree p I i + P.y j * p ^ m < (s + r - j) * T * p ^ m →
    (segmentPoint p m z.x (P.auxiliary z j) Q).coeff I ∈ 𝔅 * evalSpace p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)

def ActiveKeysFromInitialStage : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : Wiring s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : WittCoordinatePolynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : SystemData2 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S),
      P.StageHypotheses p m D W T θ B e t g K S η ρ Q z w →
  Γ = stageWeightParameter m D (s + r) → θ' ≤ stageThresholdBound m D (s + r) → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
  stageSpace p m Γ T θ' P.j₁ P z Q ⊆ (𝔅 : Set S) →
  ActiveKeysBounded p m Γ (θ' + 1) z.x Q (𝔅 * evalSpace p K (m + 1) w ((g + k + 2) ^ 5 : ℕ))

def RowInterpolation : Prop := ∀ (p : ℕ) [Fact p.Prime] (m D W T θ B e t g Γ θ' k : ℕ) (K S η : Type)
    [Field K] [CharP K p]
  [Field S] [Algebra K S] (s r : ℕ) (φ : Type) (P : Wiring s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : WittCoordinatePolynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : SystemData2 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔄 : Submodule K S) (j : Fin (s + 1))
  (f : φ), P.StageHypotheses p m D W T θ B e t g K S η ρ Q z w →
  2 * m + 2 ≤ Γ → m + Γ + θ' + (g + 1) ^ 3 ≤ k →
      ActiveKeysBounded p m Γ θ' z.x Q (𝔄 * evalSpace p K (m + 1) w ((g + k + 2) ^ 5 : ℕ)) →
  P.j₁ ≤ j.val → (∀ j' : ℕ, j.val < j' → j' ≤ s → stageSpace p m Γ T θ' j' P z Q ⊆ (𝔄 : Set S)) →
  stageSpace p m Γ T θ' j P z Q ⊆ ((Submodule.span K {(z.β (some j) f).coeff 0 ^ p ^ m} *
      evalSpace p K (m + 1) (P.variableAssignment z (some j) f) ((2 * g + k + 2) ^ 11 : ℕ) ⊔
    (𝔄 ⊔ differenceEquationSpan p m k ρ z) * evalSpace p K (m + 1) w ((2 * g + k + 2) ^ 11 : ℕ) :
        Submodule K S) : Set S)

def GlobalStageBound (G : ℕ → ℕ → ℕ) : Prop := ∀ m D : ℕ, ∃ e ≤ G m (D + 1),
    ∀ (p : ℕ) [Fact p.Prime] (W T θ B t g k : ℕ)
  (K S η : Type) [Field K] [CharP K p] [Infinite K] [Field S] [Algebra K S] (s r : ℕ) (φ : Type)
  (P : Wiring s r φ)
  (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) (WittVector p K)) (Q : WittCoordinatePolynomial K (m + 1) (Fin s ⊕ Fin r))
  (z : SystemData2 s r φ (WittVector p S)) (w : η → WittVector p S) (𝔅 : Submodule K S),
      P.StageHypotheses p m D W T θ B e t g K S η ρ Q z w →
  G m (D + 1) ≤ g → (g + 2) ^ 4 ≤ k → ActiveKeysBounded p m (stageWeightParameter m D (s + r))
      (stageThresholdBound m D (s + r) + 1) z.x Q 𝔅 →
  (∀ f, (z.x P.l₁).coeff 0 ^ (e * p ^ m) ∈ Submodule.span K {(z.β none f).coeff 0 ^ p ^ m} *
      evalSpace p K (m + 1) (P.variableAssignment z none f) k ⊔ 𝔅 * evalSpace p K (m + 1) w k) ∧
    ∃ y ∈ evalSpace p K (m + 1) w k, (z.x P.l₁).coeff 0 ^ (e * p ^ m) * y = 1

def TerminalStageBoundReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → TangentSubstitutionFiltration → WeightBoundRelaxation → WeightBoundOfSlotDegreeSum →
    FilteredSpanReindexMono → TerminalStageCoefficientBound
def LocalStageCoefficientBound : Prop := PeriodRepresentation.weightedSpanLawsStatement → RescaledChartFiltration → RescalingFormulaBoundMono → WeightBoundOfSlotDegreeSum →
    LocalChartCoefficientBound
def ChartTailBoundReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → LinearSubstitutionCoeffFormula → SegmentBlockMatrixTransfer → ChartTailDegreeBound
def StageBetaBoundReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → LinearSubstitutionCoeffFormula → HighDegreeCoeffFiltration → TriangularPivotFiltration →
    WeightBoundOfSlotDegreeSum →
  LocalChartCoefficientBound → ChartTailDegreeBound → StageBetaCoefficientBound
def StageInverseReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → BoundedStageMatrixInverse
def StageTailBoundReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → LinearSubstitutionCoeffFormula → SegmentBlockMatrixTransfer → BoundedStageMatrixInverse →
    StageTailBoundFromNext
def ActiveKeyBoundReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → LinearSubstitutionCoeffFormula → IdentitySegmentEqualsShift → WeightBoundOfSlotDegreeSum → BoundedStageMatrixInverse →
    ActiveKeysFromInitialStage
def RowInterpolationReduction : Prop := PeriodRepresentation.weightedSpanLawsStatement → HighDegreeCoeffFiltration → WeightBoundOfSlotDegreeSum → TerminalStageCoefficientBound → StageBetaCoefficientBound →
    StageTailBoundFromNext →
  RowInterpolation
def GlobalStageEstimate : Prop := PeriodRepresentation.weightedSpanLawsStatement → UnitWeightSlotDegreeFormula → ∀ G, LayeredLineFamily G → GlobalStageBound G
def StageSequenceBound : Prop := StageCriterionFromGenerators → PeriodRepresentation.weightedSpanLawsStatement → WeightBoundOfSlotDegreeSum → SegmentCoefficientFiltrationBound →
    FilteredSpanReindexMono →
  UnitWeightSlotDegreeFormula → RowInterpolation → ActiveKeysFromInitialStage → ∀ G, GlobalStageBound G → StageChainWittFiltration G

end ArithmeticCore.FixedDegree2

end
