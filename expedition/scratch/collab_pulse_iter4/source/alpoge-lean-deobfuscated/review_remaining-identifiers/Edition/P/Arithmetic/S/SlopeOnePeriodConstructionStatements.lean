/- Reading edition
Defines the three linear forms, auxiliary relation indices, weighted triples and
arithmetic and polynomial hypotheses used to reduce slope one abc to binary period bounds.
-/

import P.Arithmetic.B.BinaryPeriodReductionStatements
import P.Arithmetic.E.ExplicitAbcArithmeticStatements
import P.Arithmetic.S.SquarefreeFormHeightAssemblyInputs
import P.Arithmetic.W.WittAuxiliaryGrowthParameters

open scoped BigOperators
noncomputable section
namespace ArithmeticCore.Flat.One
open AuxiliaryTheory AuxiliaryTheory.CoordinateModels.WittPolynomials MvPolynomial NumberField HeightElimination ArithmeticCore.NumberFields Module IsDedekindDomain
open ArithmeticCore.Gadget ArithmeticCore.Gadget.LocalCertificateExistence
open AuxiliaryTheory.PrimeCoordinates (PrimeFieldClosure)

abbrev RelationIndex3 (r : ℕ) : Type := Fin 3 × Option (Fin (r ^ 2))
abbrev Constraint (r : ℕ) : Type := Fin 2 ⊕ RelationIndex3 r × Fin 3
def periodSlopes : Fin 3 → ℤ := ![0, 1, -1]
def joinedRays {R : Type} [CommRing R] (j : Fin 3) (a b : R) : R := b - periodSlopes j * a
namespace RelationIndex3
variable {r : ℕ} (f : RelationIndex3 r)
def e : ℕ := f.2.elim r (· + 1)
def lossWeight : Fin 3 → ℕ := f.2.elim ![1, 2, r + 1] fun _ => ![4, 8 * f.e + 9, 12 * f.e + 8]
def constraintPolynomial : MvPolynomial (Constraint r) ℤ :=
  X (.inr (f, 2)) * joinedRays f.1 (X (.inl 0)) (X (.inl 1)) - X (.inr (f, 0)) ^ f.e * X (.inr (f, 1))
def multiplicityExponent (s l m : ℕ) : ℕ := baseMultiplicity m * ((f.e - 1) * l - s * f.e) - (f.e + m + 1)
end RelationIndex3
def lossWeight (r : ℕ) : Constraint r → ℕ := Sum.elim (fun _ => 1) fun x => x.1.lossWeight x.2
structure BoundedIntegralRepresentation {F : Type} [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) : Prop where
  eq : 2 * x * b = (b - a : 𝓞 F) ∧ ∀ j, joinedRays j a b ≠ 0
  mem : Δ ∣ a ∧ Δ ∣ b ∧ Δ ≠ 0 ∧ 32 * (logHouse Δ + Real.log (3 * idealApproximationConstant F)) ≤ θ
  le : logHouse a ≤ θ ∧ ∀ j, logHouse (joinedRays j a b) ≤ θ
  ge : ∀ v : InfinitePlace F, Real.exp (θ - 5) ≤ max (v a) (v b)
def AdmissibleTriple {F : Type} [Field F] [NumberField F] {r : ℕ} (f : RelationIndex3 r) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) (t : Fin 3 → 𝓞 F) :
    Prop := (∀ i, t i ≠ 0 ∧ Δ ∣ t i ∧ logHouse (t i) ≤ f.lossWeight i * θ) ∧ t 2 * joinedRays f.1 a b = t 0 ^ f.e * t 1

def RootConstraintExpansion : Prop := ∀ (p : ℕ) [Fact p.Prime] (r s l m k : ℕ) (f : RelationIndex3 r) (P : CoordPolynomial (PrimeFieldClosure p) (constantDepth 2 (m + 1))), 1 ≤ r →
  4 * (r ^ 2 + 2) * depthScaledWeightBound s l m + 1 ≤ k → P ∈ rootConstraintSpace p (PrimeFieldClosure p) m (fun j => (periodSlopes j : ResidueClosureWittVectors p)) (r ^ 2) l (baseMultiplicity m) s →
  InWeightedSpanModuloRelations p (m + 1) k RelationIndex3.constraintPolynomial (lossWeight r) (X (.inr (f, 2)) ^ depthScaledWeightBound s l m)
    (fun _ : Unit => X (.inr (f, 0)) ^ f.multiplicityExponent s l m) (fun _ => f.multiplicityExponent s l m * f.lossWeight 0) Finset.univ
    (auxiliaryDegreeAllowance s l m + depthScaledWeightBound s l m * f.lossWeight 2)
    (ev (PrimeFieldClosure p) (constantDepth 2 (m + 1)) (fun i => wittVariables p (fun _ : Constraint r => m + 1) (PrimeFieldClosure p) (.inl i)) P)
def BasePairExistence : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (ν : ℝ), x ≠ 0 → x ≠ 1 → Δ ≠ 0 →
  4 * (logHouse Δ + Real.log (3 * idealApproximationConstant F)) ≤ ν → 8 * ν ≤ StatementData.ht x → ∃ a b, BoundedIntegralRepresentation x Δ (StatementData.ht x + ν) a b ∧
    Real.log (Ideal.absNorm (Ideal.span {a, b})) ≤ finrank ℚ F * (ν + 1)
def FinitePlaceTripleExistence : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (f : RelationIndex3 r)
  (S : Finset (HeightOneSpectrum (𝓞 F))) (y : HeightOneSpectrum (𝓞 F) → ℕ), BoundedIntegralRepresentation x Δ θ a b → f.2.isSome →
  (∀ v ∈ S, 0 < y v ∧ primeMultiplicity2 v Δ ≤ y v ∧ f.e * y v ≤ primeMultiplicity2 v (joinedRays f.1 a b)) →
  ∃ t, AdmissibleTriple f Δ θ a b t ∧ ∀ v ∈ S, primeMultiplicity2 v (t 0) = y v ∧ primeMultiplicity2 v (t 2) = primeMultiplicity2 v Δ
def InfinitePlaceTripleExistence : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F) (r : ℕ) (j : Fin 3),
  2 ≤ r → 4 * r ≤ θ → BoundedIntegralRepresentation x Δ θ a b → ∃ t, AdmissibleTriple ((j, none) : RelationIndex3 r) Δ θ a b t ∧ ∀ v : InfinitePlace F,
    r * Real.log (v (t 0)) ≤ (r - 1) * θ + Real.log (v ((joinedRays j a b : 𝓞 F) : F)) ∧ (r + 1) * θ - 2 * r ≤ Real.log (v (t 2))
def LocalPlaceBounds : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (Δ : 𝓞 F) (θ : ℝ) (a b : 𝓞 F), BoundedIntegralRepresentation x Δ θ a b →
  ∃ (S : Finset (HeightOneSpectrum (𝓞 F))) (j : HeightOneSpectrum (𝓞 F) → Fin 3) (j' : InfinitePlace F → Fin 3),
    let G := ∑ v ∈ S, primeMultiplicity2 v (joinedRays (j v) a b) * mass2 v +
      ∑ v : InfinitePlace F, v.mult * (θ - Real.log (v ((joinedRays (j' v) a b : 𝓞 F) : F)))
    finrank ℚ F * (3 * StatementData.ht x - 20) ≤ G ∧ G ≤ finrank ℚ F * (3 * θ) ∧
    ∑ v ∈ S, mass2 v ≤ finrank ℚ F * StatementData.logarithmicRadical2 x ∧ ∑ v ∈ S, primeMultiplicity2 v Δ * mass2 v ≤ finrank ℚ F * logHouse Δ

def clippedFloor (t : ℕ) : ℕ := exponentR2 3 t
def certificateLevel (t : ℕ) : ℕ := auxiliaryLength (rootAuxiliaryOffset 3) 3 t
def order (t : ℕ) : ℕ := certificateDepth 3 (certificateLevel t) + 1
def count2 (t : ℕ) : ℕ := max (10 * clippedFloor t ^ 2) (order t)
def certificateWeightBound (t : ℕ) : ℕ :=
  20 * clippedFloor t ^ 2 * depthScaledWeightBound (rootAuxiliaryOffset 3) (certificateLevel t) (certificateDepth 3 (certificateLevel t)) + certificateSizeBound 3 (certificateLevel t)
def heightBoundFactor (t : ℕ) : ℕ := clippedFloor t * (clippedFloor t ^ 2 + order t)
def SlopeOnePeriodCover : Prop := ∀ (F : Type) [Field F] [NumberField F] (x : F) (t : ℕ), x ≠ 0 → x ≠ 1 →
  heightBoundFactor t * taylorJetHeightBound (order t) F ≤ StatementData.ht x → StatementData.logarithmicRadical2 x ≤ (1 - 1 / (t + 1)) * StatementData.ht x →
  ∃ c : WeightedPolynomialPlaceData F (order t) (certificateWeightBound t) (Constraint (clippedFloor t)) (RelationIndex3 (clippedFloor t)) (RelationIndex3 (clippedFloor t)) Unit,
    StatementData.ht x ≤ c.θ ∧ c.AdmissiblePair .inl ∧ ∀ (p : ℕ) [Fact p.Prime], certificateWeightBound t < p →
      ∃ (h : MvPolynomial (Fin 2) (PrimeFieldClosure p)) (δ : ℕ), h ≠ 0 ∧ h.IsHomogeneous δ ∧ δ ≤ certificateWeightBound t ∧
        wittFrobeniusSubstitution p (fun _ : Constraint (clippedFloor t) => order t) (PrimeFieldClosure p) (rename .inl h) ∈
          Submodule.span (PrimeFieldClosure p) {P | c.admitsExpansions p P} * weightAtMost p _ (PrimeFieldClosure p) 1 (certificateWeightBound t)
def discriminantCoefficient (t : ℕ) : ℕ := 40 * order (t + 1) ^ 3 * heightBoundFactor (t + 1)

def BasePairReduction : Prop := fractionalIdealPlaceBounds → BasePairExistence
def FinitePlaceTripleReduction : Prop := ExplicitAbc.IntegralCongruenceApproximation → FinitePlaceTripleExistence
def InfinitePlaceTripleReduction : Prop := fractionalIdealPlaceBounds → InfinitePlaceTripleExistence
def PeriodCoverReduction : Prop := FlatMultiplierExists → BasePairExistence → FinitePlaceTripleExistence → InfinitePlaceTripleExistence → LocalPlaceBounds → RootConstraintExpansion →
  auxiliaryPolynomialFamilyExists 3 (rootAuxiliaryOffset 3) (certificateDepth 3) (certificateSizeBound 3) → SlopeOnePeriodCover
def SlopeOneReduction : Prop := SlopeOnePeriodCover → ∀ (E : ℕ → ℕ) (C : ℕ → ℕ → ℕ), (∀ t, 2 ≤ E t) →
  (∀ t, BinaryPeriodBound (E t) (order (t + 1)) (count2 (t + 1)) (C t)) →
  sourceSlopeOneWith discriminantCoefficient (fun t => C t (certificateWeightBound (t + 1)) + discriminantCoefficient t) E
def DiscriminantCoefficientBound : Prop := ∀ t, discriminantCoefficient t ≤ 2 ^ (2 ^ 13 * (t + 2))

end ArithmeticCore.Flat.One
