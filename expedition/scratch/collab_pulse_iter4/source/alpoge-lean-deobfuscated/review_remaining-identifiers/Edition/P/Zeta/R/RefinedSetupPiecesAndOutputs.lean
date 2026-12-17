/- Reading edition
Defines derived scales, admissible weight conditions, the sector pieces combining given
profiles with complementary blocks, transvected inputs, joint outputs, entropy budgets and
prime-restricted supports used in the refined argument.
-/

module

public import P.Zeta.Z.ZeroDensitySetupRecords
public import P.Zeta.F.FlattenedBandProfiles
public import P.Zeta.P.PrimeCorrelationTailLowerBound

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {Support2 : ZeroDensityData L β₀ A a c B} {K₀ Q cH windowProfileFamily2 bound5 upperExponent : ℕ}

namespace ZeroDensityData

variable (Support2)

def a₀ : ℝ := Support2.h * Support2.x

def stepFiber (b : Fin Support2.I) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := bucketWeight L Support2.η Support2.matrixBlock Support2.start Support2.ψ b

def exponentBound : ℕ := ⌈Support2.x * Real.log Support2.x ^ 2⌉₊

def twiceSquareScale : ℝ := 2 * Support2.x ^ 2 * Support2.a₀

def scaledWeightPerPrime (p : Place2 L) : ℝ := Support2.exponentBound * Support2.a₀ / (p.1.P : ℕ)

end ZeroDensityData

def ZeroDensityData2.admissibleWeight (E : ZeroDensityData2 L) (m : ℕ) (s : ℝ) (v : ZeroDensityData2.WeightProfile L) : Prop :=
  (∀ τ j d, v τ j d ≤ 1) ∧ (∀ τ j d, m ≤ d → v τ j d = 0) ∧ (∀ τ j d, (E.A : ℝ) * v τ j d ≤ s) ∧
    GaloisWeightFamily.On2 E.g m (E.weight3 v) ∧
    ∃ f : ZeroDensityData2.DepthProfile L, (∀ τ j, f τ j ≤ m) ∧ (∀ τ k μ, E.weight3 v τ k μ ≤ E.weightLevelSet f τ k μ) ∧
      ∀ V, E.classMass f V ≤ m / 2


namespace RefinedSetup

variable (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent)

def logBaseModulus : ℝ := Real.log R.q₀

def componentInterval : ℕ := blockCount2 R.agreeOn R.logBaseModulus

abbrev ComponentIndex2 : Type := Fin Support2.N ⊕ (Fin Support2.I × Fin R.componentInterval)

def pieceBlock : R.ComponentIndex2 → Fin Support2.I
  | .inl ν => Support2.matrixBlock ν
  | .inr bi => bi.1

def S : R.ComponentIndex2 → (L ≃ₐ[ℚ] L) → ℝ → ℝ
  | .inl ν => fun τ u => shiftedStepFunction Support2.η (fun j => (Support2.ψ ν τ j : ℝ)) (Support2.start ν) u
  | .inr bi => complementBlock R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber bi.1) bi.2

def extendedProfile2 (b : Fin Support2.I) : (L ≃ₐ[ℚ] L) → ℝ → ℝ := Support2.stepFiber b + gridWindowComplement R.agreeOn R.logBaseModulus Support2.sc.n (Support2.stepFiber b)

def gatheredBoxSum (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) : Support2.w.W.M.F :=
  haveI := Support2.qNeZero
  coneSum Finset.univ fun k => R.ℛ.evalOrZero (indicatorProfile2 Support2.a₀ (R.S k)) Support2.q (X k)

def q' : ℕ := Q ^ R.r' * R.q₀ ^ Support2.sc.n

def transvectedInputs (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q') :
    R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q :=
  fun k => Support2.w.shiftByIntegralVector 1 (X k) fun o => -Support2.w.galoisIntegerLift 1 (blockPoints (R.pieceBlock k)) o

def coordinatePartition (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q') : Support2.w.W.M.F :=
  partitionValue Support2.w.W fun o => fun k => R.transvectedInputs X blockPoints k o

def entropyBudget2 : ℝ := Fintype.card R.ComponentIndex2 * Fintype.card Support2.w.D * Real.log Support2.q

def jointCoordinatePartition (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q') : Support2.w.W.M.F :=
  partitionValue Support2.w.W fun o => ((fun b => coordReduce (Support2.w.galoisConjugateBasis 1) (Q ^ R.r') (Support2.w.galoisIntegerLift 1 (blockPoints b) o)), fun k => R.transvectedInputs X blockPoints k o)

end RefinedSetup

namespace RefinedSetup

variable (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent)

instance qPrime_neZero : NeZero R.q' := ⟨by
  unfold q'; exact mul_ne_zero (pow_ne_zero _ R.hQPrime.ne_zero) (pow_ne_zero _ R.hqZeroPrime.ne_zero)⟩


def largePrimeSupport : Finset (Place2 L) := R.supp.filter fun p => K₀ < (p.1.P : ℕ)

def suppAtQ : Finset (Place2 L) := R.supp.filter fun p => (p.1.P : ℕ) = Q



def boxWithWeightedPartition (p : Place2 L) (hp : p ∈ R.supp) (v : Fin Support2.I → ZeroDensityData2.WeightProfile L) (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q)
    (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q') : Support2.w.W.M.F :=
  coneSum Finset.univ (fun b => (R.localZeroDensityData p hp).A • R.ℛ.evalOrZero ((R.localZeroDensityData p hp).weight3 (v b)) R.q' (blockPoints b)) ⊞₂
    (Support2.scaledWeightPerPrime p).toNNReal • R.coordinatePartition X blockPoints

def hPart2 (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q') : Support2.w.W.M.F :=
  Support2.twiceSquareScale.toNNReal • R.jointCoordinatePartition X blockPoints

def flatCount (p : Place2 L) (hp : p ∈ R.supp) (b : Fin Support2.I) : ZeroDensityData2.DepthProfile L := fun τ j =>
  ∑ k ∈ Finset.univ.filter (fun k => R.pieceBlock k = b), (R.localZeroDensityData p hp).flat Support2.a₀ (R.S k) τ j

def inputsNondegenerate (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q') : Prop :=
  haveI := Support2.qNeZero
  Uniform2 fun o => ((fun k => X k o), fun b => blockPoints b o)

end RefinedSetup

namespace RefinedSetup

variable (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent)

def attachedLargePrimeSupport : Finset R.supp := R.supp.attach.filter fun p => K₀ < (p.1.1.P : ℕ)

def attachedSuppAtQ : Finset R.supp := R.supp.attach.filter fun p => (p.1.1.P : ℕ) = Q

abbrev L' (p : R.supp) : ZeroDensityData2 L := R.localZeroDensityData p.1 p.2

end RefinedSetup

end ZetaTheory
