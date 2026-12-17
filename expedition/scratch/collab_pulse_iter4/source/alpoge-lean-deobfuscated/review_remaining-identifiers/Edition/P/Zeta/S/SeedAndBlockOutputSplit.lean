/- Reading edition
Splits the joint output into seed pieces and complementary block pieces, defines
transvected input tuples with their projected high parts, and an inverse scale parameter.
-/

module

public import P.Zeta.R.RefinedSetupPiecesAndOutputs

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ZetaTheory

open ZeroEstimates ZeroEstimates.Field AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {Support2 : ZeroDensityData L β₀ A a c B} {K₀ Q cH windowProfileFamily2 bound5 upperExponent : ℕ}

namespace OutputSplit

variable (R : RefinedSetup Support2 K₀ Q cH windowProfileFamily2 bound5 upperExponent)

def seedOutput (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) : Support2.w.W.M.F :=
  haveI := Support2.qNeZero
  coneSum Finset.univ fun ν : Fin Support2.N => R.ℛ.evalOrZero (indicatorProfile2 Support2.a₀ (R.S (.inl ν))) Support2.q (X (.inl ν))

def blockOutput2 (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) : Support2.w.W.M.F :=
  haveI := Support2.qNeZero
  coneSum Finset.univ fun bi : Fin Support2.I × Fin R.componentInterval => R.ℛ.evalOrZero (indicatorProfile2 Support2.a₀ (R.S (.inr bi))) Support2.q (X (.inr bi))

def LevelState (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q') :
    SampleDomain → (R.ComponentIndex2 → ResidueVector Support2.w.D Support2.q) :=
  fun o k => R.transvectedInputs X blockPoints k o

def pairedResidueFamily (X : R.ComponentIndex2 → SampleDomain → ResidueVector Support2.w.D Support2.q) (blockPoints : Fin Support2.I → SampleDomain → ResidueVector Support2.w.D R.q') :
    SampleDomain → (Fin Support2.I → ResidueVector Support2.w.D (Q ^ R.r')) × (R.ComponentIndex2 → ResidueVector Support2.w.D Support2.q) :=
  fun o => ((fun b => coordReduce (Support2.w.galoisConjugateBasis 1) (Q ^ R.r') (Support2.w.galoisIntegerLift 1 (blockPoints b) o)), fun k => R.transvectedInputs X blockPoints k o)

def inverseSupportScale : ℝ := (Support2.x * (1 + doubleLowerThreshold R.chain2 R.supp))⁻¹

def cappedErrorScale : ℝ := min (inverseSupportScale R) (Support2.x ^ (-14 : ℝ))

end OutputSplit


end ZetaTheory
