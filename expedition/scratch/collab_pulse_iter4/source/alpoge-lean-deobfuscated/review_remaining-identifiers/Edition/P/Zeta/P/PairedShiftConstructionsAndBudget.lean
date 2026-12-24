/- Reading edition
Defines the shifted digit arrays obtained by subtracting a lifted block value, the
associated partition elements, an entropy budget, a combined profile sum, and the
hypothesis bundle controlling these constructions.
-/

module

public import P.Zeta.L.LocalSequenceCoverStructure

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ZetaTheory.ZeroDensityData2

open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable (E : ZeroDensityData2 L) {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def shiftByLift (matrixBlock : κ → ι) {q q' : ℕ} (X : κ → SampleDomain → ResidueVector E.w.D q) (blockPoints : ι → SampleDomain → ResidueVector E.w.D q') :
    κ → SampleDomain → ResidueVector E.w.D q :=
  fun k => E.w.shiftByIntegralVector 1 (X k) fun o => -E.w.galoisIntegerLift 1 (blockPoints (matrixBlock k)) o

def shiftedPartition2 (matrixBlock : κ → ι) {q q' : ℕ} (X : κ → SampleDomain → ResidueVector E.w.D q) (blockPoints : ι → SampleDomain → ResidueVector E.w.D q') :
    E.w.W.M.F :=
  partitionValue E.w.W fun o => fun k => E.shiftByLift matrixBlock X blockPoints k o

def reducedPairPartition (matrixBlock : κ → ι) (N : ℕ) {q q' : ℕ} (X : κ → SampleDomain → ResidueVector E.w.D q) (blockPoints : ι → SampleDomain → ResidueVector E.w.D q') :
    E.w.W.M.F :=
  partitionValue E.w.W fun o => ((fun b => coordReduce (E.w.galoisConjugateBasis 1) N (E.w.galoisIntegerLift 1 (blockPoints b) o)), fun k => E.shiftByLift matrixBlock X blockPoints k o)

def entropyBudget (κ : Type) [Fintype κ] (q : ℕ) : ℝ := Fintype.card κ * Fintype.card E.w.D * Real.log q

def pairedProfileSum (matrixBlock : κ → ι) (Θ : ι → GaloisWeightFamily L) (s : ℝ) {q q' : ℕ} [NeZero q'] (X : κ → SampleDomain → ResidueVector E.w.D q)
    (blockPoints : ι → SampleDomain → ResidueVector E.w.D q') : E.w.W.M.F :=
  coneSum Finset.univ (fun b => E.A • E.ℛ.evalOrZero (Θ b) q' (blockPoints b)) ⊞₂ s.toNNReal • E.shiftedPartition2 matrixBlock X blockPoints

def HasPairedSetup (integerShift : ℕ) (matrixBlock : κ → ι) (m q q' : ℕ) [NeZero q] [NeZero q'] (X : κ → SampleDomain → ResidueVector E.w.D q)
    (blockPoints : ι → SampleDomain → ResidueVector E.w.D q') : Prop :=
  1 ≤ m ∧ (m : ℝ) ≤ E.Z ∧ Uniform2 (fun o => ((fun k => X k o), fun b => blockPoints b o)) ∧
    (Fintype.card ι : ℝ) ≤ E.Z ^ integerShift ∧ (Fintype.card κ : ℝ) ≤ E.Z ^ integerShift ∧
    E.entropyBudget κ q ≤ E.Z ^ integerShift ∧ E.entropyBudget ι q' ≤ E.Z ^ integerShift ∧ IsAdmissibleExtension E.w E.sc m q ∧ IsAdmissibleExtension E.w E.sc m q' ∧
    (Fintype.card E.w.D : ℝ) * q' ≤ E.sc.τ * q / 32 ∧ q * E.Υ ≤ E.top ∧ q' * E.Υ ≤ E.top

end ZetaTheory.ZeroDensityData2

end
