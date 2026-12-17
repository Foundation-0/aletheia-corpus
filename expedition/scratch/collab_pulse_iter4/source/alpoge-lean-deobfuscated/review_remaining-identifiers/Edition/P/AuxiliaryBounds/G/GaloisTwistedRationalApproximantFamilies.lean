/- Reading edition
Defines limit data for a Galois number field with compatible reductions modulo prime
powers, near-residue conditions, and families of rational approximants whose reductions
lie close to digit cones for most good primes.
-/

module
public import P.AuxiliaryBounds.Q.QuantitativeNumberFieldModelBounds
public import P.ZeroEstimates.C.CoordinateReductionMod
public import P.AuxiliaryBounds.H.HeightAndRationalityTransfer

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

structure Setup2 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] extends LocalExpansionData L where
  supportedSet : ℝ
  m0 : ℕ
  reduction8 : BoxEstimates toLocalExpansionData supportedSet m0
  uniform_zilber_pink_of_reduction : StandardWindowConventions
  core : ∀ P : Nat.Primes, Core (A.res P)
  digits : ∀ P : Nat.Primes, WeightedSupportData (p := (P : ℕ)) (core P).W'
  sys : ∀ P : Nat.Primes, 7 ≤ (P : ℕ) → AuxiliaryTheory.CoordinateModels.Scheme2 (digits P)
  SubFamily : Set Nat.Primes
  hPrimeCondition4 : ∀ P ∈ SubFamily, Good L P
  ι : ∀ P : Nat.Primes, P ∈ SubFamily → 𝓞 L →+* algClosureZMod P
  reduction_exists : ∀ P : Nat.Primes, P ∈ SubFamily → ∀ n : ℕ, 𝓞 L →+* ZMod ((P : ℕ) ^ n)
  atBadPrimes : ∀ (P : Nat.Primes) (hP : P ∈ SubFamily) (n : ℕ) (a : 𝓞 L),
    (((reduction_exists P hP (n + 1) a).val : ℕ) : ZMod ((P : ℕ) ^ n)) = reduction_exists P hP n a
  mapApply : ∀ (P : Nat.Primes) (hP : P ∈ SubFamily) (a : 𝓞 L), ι P hP a = (((reduction_exists P hP 1 a).val : ℕ) : algClosureZMod P)


namespace Setup2
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : Setup2 L)

def toBase5 : ZeroEstimates.Setup2 := ⟨w.A, w.deg, w.additionLawsExistIff, w.exact, w.uniform_zilber_pink_of_reduction, w.core, w.digits, w.sys⟩

open Classical in
def primePowerReduction (P : Nat.Primes) (n : ℕ) : 𝓞 L →+ ZMod ((P : ℕ) ^ n) :=
  if hP : P ∈ w.SubFamily then (w.reduction_exists P hP n).toAddMonoidHom else 0

open Classical in
def reduce2 (P : Nat.Primes) (y : w.W.M.F) : (w.A.res P).M.F :=
  if hP : P ∈ w.SubFamily then w.restrictValue ⟨⟨P, w.ι P hP⟩, w.hPrimeCondition4 P hP⟩ y else 0

def primePoint (P : Nat.Primes) (hP : P ∈ w.SubFamily) : Place2 L := ⟨⟨P, w.ι P hP⟩, w.hPrimeCondition4 P hP⟩

abbrev galoisIntegerLift (β : L ≃ₐ[ℚ] L) {q : ℕ} (X : SampleDomain → ResidueVector w.D q) : SampleDomain → 𝓞 L := fun o => lift2 (w.galoisConjugateBasis β) (X o)

abbrev shiftByIntegralVector (β : L ≃ₐ[ℚ] L) {q : ℕ} (X : SampleDomain → ResidueVector w.D q) (t : SampleDomain → 𝓞 L) : SampleDomain → ResidueVector w.D q :=
  fun o => shiftByElement (w.galoisConjugateBasis β) (X o) (t o)



def Support2 (ω : PrimeWeights2) : Prop := ↑ω.S ⊆ w.SubFamily

def nearResidues (P : Nat.Primes) (n : ℕ) [NeZero ((P : ℕ) ^ n)] (τ : ℝ) (E : SampleDomain → ZMod ((P : ℕ) ^ n))
    (V : SampleDomain → 𝓞 L) : Prop :=
  Uniform2 E ∧ prob (fun o => E o ≠ w.primePowerReduction P n (V o)) ≤ τ

def EncodesPermutation (ω : PrimeWeights2) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (β : L ≃ₐ[ℚ] L) {q : ℕ}
    (X : SampleDomain → ResidueVector w.D q) (x : w.W.M.F) (e τ ε : ℝ) : Prop :=
  ω.ForMostGoodPrimes ε fun P => ∀ E : SampleDomain → ZMod ((P : ℕ) ^ n), w.nearResidues P n τ E (fun o => lift2 (w.galoisConjugateBasis β) (X o)) →
    dist (w.reduce2 P x) (w.toBase5.cone2 P n a E) ≤ e

structure RationalApproximantFamily (ω : PrimeWeights2) (β : L ≃ₐ[ℚ] L) (q : ℕ) [NeZero q] (n : ℕ)
    (a : ℕ → ℝ → ℝ≥0) (R B e τ ε : ℝ) where
  Y : (SampleDomain → ResidueVector w.D q) → w.W.M.F
  eqv : Eqv Y
  outputNode : ∀ X, Uniform2 X → InFixedPolar (Y X)
  fix : ∀ X, Uniform2 X → Invariant2 X (Y X)
  approx : ∀ X, Uniform2 X → w.PathApproximation (Y X) R B e
  names : ∀ X, Uniform2 X → w.EncodesPermutation ω n a β X (Y X) e τ ε

end Setup2

end ZeroEstimates.Field.Quantitative2
