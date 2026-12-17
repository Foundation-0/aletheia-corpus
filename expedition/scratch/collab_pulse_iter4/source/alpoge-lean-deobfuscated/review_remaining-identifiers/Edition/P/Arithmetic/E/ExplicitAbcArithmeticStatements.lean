/- Reading edition
Defines arithmetic input conditions, local approximation and transfer estimates, and the
implications connecting auxiliary representations to the slope two height bound.
-/

import P.Arithmetic.E.ExplicitAbcWittFormDefinitions
import P.Arithmetic.F.FlatnessAuxiliaryStatements
import P.Arithmetic.P.ParametricAbcHeightBounds

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat.ExplicitAbc
open MvPolynomial NumberField HeightElimination ArithmeticCore.NumberFields Module IsDedekindDomain

section Defs
variable {F : Type} [Field F] [NumberField F]
def differentOrder (v : HeightOneSpectrum (𝓞 F)) : ℕ := multiplicity v.asIdeal (differentIdeal ℤ (𝓞 F))
structure BoundedIntegralRepresentation (x : F) (θ : ℝ) (a b : 𝓞 F) : Prop where
  eq : x * ((a + b : 𝓞 F) : F) = a ∧ a * b * (a + b) ≠ 0
  mem : a ∈ differentTimesRadical F ∧ b ∈ differentTimesRadical F
  le : logHouse a ≤ θ ∧ logHouse b ≤ θ ∧ logHouse (a + b) ≤ θ ∧ taylorJetHeightBound 2 F ≤ θ
  ge : ∀ v : InfinitePlace F, Real.exp (θ - 3) ≤ max (v a) (v b)
def localAssignment {r : ℕ} (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) : Constraint r → 𝓞 F := Sum.elim ![a, b] fun x => t x.2
structure AdmissibleTriple {r : ℕ} (f : RelationIndex3 r) (θ : ℝ) (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) : Prop where
  flat : t 3 = 1 ∧ ∀ i, HasConstantTaylorJet 2 (t i) ∧ logHouse (t i) ≤ f.lossWeight i * θ
  rel : aeval (localAssignment a b t) f.constraintPolynomial = 0
  form : ∀ s, aeval (localAssignment a b t) (f.tripleForm s) ≠ 0 ∧ logHouse (aeval (localAssignment a b t)
      (f.tripleForm s)) ≤ f.formWeight s * θ
def finiteOrders {r : ℕ} (f : RelationIndex3 r) (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) (v : HeightOneSpectrum (𝓞 F)) (s : Fin 6) : ℝ :=
  primeMultiplicity2 v (aeval (localAssignment a b t) (f.tripleForm s))
def infiniteOrders {r : ℕ} (f : RelationIndex3 r) (θ : ℝ) (a b : 𝓞 F) (t : Fin 5 → 𝓞 F) (v : InfinitePlace F) (s : Fin 6) : ℝ :=
  f.formWeight s * θ - Real.log (v ((aeval (localAssignment a b t) (f.tripleForm s) : 𝓞 F) : F))
end Defs
def AdmissibleScale {r : ℕ} (f : RelationIndex3 r) (m δ y : ℕ) : Prop := f.isLeft ∧ δ + 1 ≤ f.e * y ∧ y ≤ max m (δ + 1) ∧
  if f.shift then m = 0 ∧ f.e = δ + 1 ∧ f.k = 1 ∧ y = 1 else f.k * y ≤ m
def transferCost {r : ℕ} (f : RelationIndex3 r) (m δ y : ℕ) : ℕ := if f.shift then δ else max (f.e * y) (δ + 1 + m - f.k * y)

def BasePairExistence : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F), x ≠ 0 → x ≠ 1 →
  ∃ a b, BoundedIntegralRepresentation x (StatementData.ht x + taylorJetHeightBound 2 F) a b
def AuxiliaryPlaceSumBound : Prop := ∀ (r m δ : ℕ) (j : Fin 3), 2 ≤ r → ∃ (f : RelationIndex3 r) (y : ℕ),
    f.tripleIndex = j ∧ AdmissibleScale f m δ y ∧
  r * transferCost f m δ y ≤ r * min m 1 + (r + 2) * δ + m
def IntegralCongruenceApproximation : Prop := ∀ (F : Type) [Field F] [NumberField F] (S : Finset (HeightOneSpectrum (𝓞 F)))
  (c : HeightOneSpectrum (𝓞 F) → 𝓞 F) (e : HeightOneSpectrum (𝓞 F) → ℕ) (I : Ideal (𝓞 F)) (η : F) (ν : ℝ), I ≠ ⊥ →
  ∑ v ∈ S, e v * mass2 v + Real.log (Ideal.absNorm I) + ∑ v : InfinitePlace F, v.mult * Real.posLog (v η) ≤ finrank ℚ F * ν →
  ∃ z : 𝓞 F, z ≠ 0 ∧ (∀ v ∈ S, z - c v ∈ v.asIdeal ^ e v) ∧ (∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ I → z ∈ v.asIdeal ^ j) ∧
    ∀ v : InfinitePlace F, v z * max 1 (v η) ≤ 3 * idealApproximationConstant F * Real.exp ν
def FinitePlaceTripleExistence : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (f : RelationIndex3 r)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (m y : HeightOneSpectrum (𝓞 F) → ℕ), BoundedIntegralRepresentation x θ a b → f.isLeft →
  (∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ primeMultiplicity2 v (![a, b, a + b] f.tripleIndex) =
      primeMultiplicity2 v (![b, a, a] f.tripleIndex) + m v ∧
    AdmissibleScale f (m v) (differentOrder v) (y v)) → ∃ t, AdmissibleTriple f θ a b t ∧ ∀ v ∈ S,
    f.OrderConditions (finiteOrders f a b t v) (finiteOrders f a b t v 0 + finiteOrders f a b t v 1 -
        transferCost f (m v) (differentOrder v) (y v)) ∧
    ∑ s, finiteOrders f a b t v s ≤ 6 * primeMultiplicity2 v (a * b * (a + b)) + 3 * transferCost f (m v) (differentOrder v) (y v)
def InfinitePlaceTripleExistence : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (j : Fin 3), 2 ≤ r →
  4 * r ≤ θ → BoundedIntegralRepresentation x θ a b → ∃ t, AdmissibleTriple (.inr j : RelationIndex3 r) θ a b t ∧ ∀ v : InfinitePlace F,
    (∀ i, v ((![a, b, a + b] j : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F)) →
    let o := infiniteOrders (.inr j : RelationIndex3 r) θ a b t v
    RelationIndex3.OrderConditions (.inr j : RelationIndex3 r) o (o 0 + o 1 - (o 0 / r + 6 * r)) ∧ o 1 ≤ 4 ∧ ∑ s, o s ≤ 3 * o 0 + 20 * r
def LocalPlaceBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (j : HeightOneSpectrum (𝓞 F) → Fin 3) (m : HeightOneSpectrum (𝓞 F) → ℕ)
  (j' : InfinitePlace F → Fin 3), BoundedIntegralRepresentation x θ a b → (∀ v, v ∈ S ↔ a * b * (a + b) ∈ v.asIdeal) →
  (∀ v ∈ S, (∀ i, primeMultiplicity2 v (![a, b, a + b] i) ≤ primeMultiplicity2 v (![a, b, a + b] (j v))) ∧
    primeMultiplicity2 v (![a, b, a + b] (j v)) = primeMultiplicity2 v (![b, a, a] (j v)) + m v) →
  (∀ (v : InfinitePlace F) i, v ((![a, b, a + b] (j' v) : 𝓞 F) : F) ≤ v ((![a, b, a + b] i : 𝓞 F) : F)) →
  let P := ∑ v : InfinitePlace F, v.mult * (θ - Real.log (v ((![a, b, a + b] (j' v) : 𝓞 F) : F)))
  finrank ℚ F * (θ - StatementData.ht x - 4) ≤ ∑ v ∈ S, primeMultiplicity2 v (![b, a, a] (j v)) * mass2 v ∧
  finrank ℚ F * (3 * StatementData.ht x - 8) ≤ ∑ v ∈ S, m v * mass2 v + P ∧
  ∑ v ∈ S, primeMultiplicity2 v (a * b * (a + b)) * mass2 v + P ≤ finrank ℚ F * (3 * θ) ∧
  ∑ v ∈ S, (min (m v) 1 : ℕ) * mass2 v ≤ finrank ℚ F * StatementData.logarithmicRadical2 x ∧
  ∑ v ∈ S, differentOrder v * mass2 v ≤ finrank ℚ F * logRootDiscriminant F

def power2 (r : ℕ) : ℕ := 10 ^ 5 * r
def representationSize (r : ℕ) : ℕ := (power2 r * degreeBound14 r + 1) ^ 6
def SlopeTwoWittCover : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ), 10 ≤ r →
  BoundedIntegralRepresentation x θ a b → θ ≤ 500 * StatementData.ht x → 40 * r ^ 2 ≤ StatementData.ht x →
  StatementData.logarithmicRadical2 x + (1 + 2 / r) * logRootDiscriminant F ≤ (1 / 2 - 4 / r) * StatementData.ht x →
  ∃ c : WeightedPolynomialPlaceData F 2 (representationSize r) (Constraint r) (RelationIndex3 r) (RelationIndex3 r)
      (Fin 6 → Fin (power2 r * degreeBound14 r + 1)),
    c.θ = θ ∧ (∀ i, c.z (.inl i) = ![a, b] i ∧ c.w (.inl i) = 1) ∧ ∀ (p : ℕ) [Fact p.Prime], representationSize r < p →
      ∀ (B A : Fin 3 → MvPolynomial (Fin 2) (AuxiliaryTheory.PrimeCoordinates.PrimeFieldClosure p)) (P :
          CombinationSystem p 2 (Constraint r)), (∀ v, IsBalancedHomogeneousPair (B v) (A v)) →
      (∀ f : RelationIndex3 r, wittForm (B f.tripleIndex) (A f.tripleIndex) (symbol p 2 f.selectedLinearForm)
          (symbol p 2 f.snd) = P) → c.admitsExpansions p (P ^ power2 r)
def clippedFloor (t : ℕ) : ℕ := 30 * (t + 1)
def slopeTwoConstant (C : ℕ → ℕ → ℕ) (t : ℕ) : ℕ := C (representationSize (clippedFloor t)) (representationSize
    (clippedFloor t)) + 40 * clippedFloor t ^ 2

def BasePairReduction : Prop := fractionalIdealPlaceBounds → BasePairExistence
def CongruencesFromIdealApproximation : Prop := fractionalIdealApproximation → IntegralCongruenceApproximation
def FinitePlaceTripleReduction : Prop := ConstantTaylorJetClosure → ZeroDifferentialGivesConstantTwoJet →
    LocalPowerCriterionForZeroDifferential → IntegralCongruenceApproximation → FinitePlaceTripleExistence
def InfinitePlaceTripleReduction : Prop := ConstantTaylorJetClosure → ZeroDifferentialGivesConstantTwoJet →
    LocalPowerCriterionForZeroDifferential → fractionalIdealPlaceBounds → InfinitePlaceTripleExistence
def PeriodCoverReduction : Prop := ZeroDifferentialGivesConstantTwoJet → LocalPowerCriterionForZeroDifferential →
    AuxiliaryPlaceSumBound → FinitePlaceTripleExistence → InfinitePlaceTripleExistence → LocalPlaceBounds →
    ConstraintPolynomialBounds →
  WittFormWeightedSpanBound → PowerExpansionFromWeightedSpan → SlopeTwoWittCover
def SlopeTwoFromArithmeticInputs : Prop := EvaluationCompatibility → BasePairExistence → SlopeTwoWittCover →
    NonvanishingInvariantWittForms → ∀ (E : ℕ) (C : ℕ → ℕ → ℕ), 2 ≤ E →
  (∀ a, 3 ≤ a → vanishingModPrimeStatement E 2 a (C a)) → sourceSlopeTwoWith (slopeTwoConstant C) E

end ArithmeticCore.Flat.ExplicitAbc
