/- Reading edition
Defines weights, reduction ideals, coarse lifts, fine digits and residue pairs for a
composite modulus built from auxiliary primes, assembling per-prime field components into
local point data.
-/

module
public import P.AuxiliaryBounds.R.RefinedScaleConditions
public import P.AuxiliaryBounds.L.LocalPointsFromFamilies
public import P.AuxiliaryBounds.W.WeightedSupportMassFunctional
public import P.AuxiliaryBounds.F.FrobeniusPairCounting
public import P.ZeroEstimates.M.MixedRadixResidueSplitting
public import P.ZeroEstimates.C.CoordinateReductionMod
public import P.AuxiliaryBounds.L.LogWeightedPairingsAndEntropyScale

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace ZeroEstimates.Field.Quantitative2
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {w : Setup2 L} {c c₁ k : ℕ} {κ : Type} [Fintype κ]
  [DecidableEq κ] {targetModulus : κ → ℕ} [∀ α, NeZero (targetModulus α)] {commonModulus : ℕ} [NeZero commonModulus]

namespace CompositeModulusData
variable (D : CompositeModulusData w c c₁ k κ targetModulus commonModulus)

def N₀ : ℕ := ∏ Q ∈ D.Qs, (Q : ℕ)

def M (α : κ) : ℕ := D.N₀ * D.u α

def Ω (α : κ) : ℕ := w.m0 * D.M α

def P₂ : Finset (Place2 L) := pairsOver D.Qs

open Classical in
def hComm4 (α : κ) (p : Place2 L) : ℝ := if p ∈ D.Ps then D.s α p else if p ∈ D.P₂ then D.a₂ else 0

open Classical in
def primeWeight3 (p : Place2 L) : ℝ := if p ∈ D.Ps then D.radius7 p else if p ∈ D.P₂ then D.a₂ else 0

open Classical in
def hCouplingError (p : Place2 L) : Ideal (𝓞 L) :=
  if p ∈ D.Ps then RingHom.ker p.1.ι * Ideal.span {((w.m0 : ℕ) : 𝓞 L)}
  else Ideal.span {((w.m0 * D.N₀ : ℕ) : 𝓞 L)}

abbrev ResiduePair (α : κ) : Type := (w.D → ZMod (D.v₁ * D.v' α)) × ResidueVector w.D w.m0

def coarseLift (X : κ × Fin D.N → SampleDomain → ResidueVector w.D commonModulus) (i : κ × Fin D.N) : SampleDomain → 𝓞 L :=
  w.galoisIntegerLift 1 fun o => midResidues w.m0 (D.M i.1) (X i o)

def fineDigits (X : κ × Fin D.N → SampleDomain → ResidueVector w.D commonModulus) (i : κ × Fin D.N) (o : SampleDomain) : D.ResiduePair i.1 :=
  outerResidues w.m0 (D.M i.1) (D.v₁ * D.v' i.1) (X i o)

def residuePair2 (X : κ × Fin D.N → SampleDomain → ResidueVector w.D commonModulus) (p : Place2 L) (i : κ × Fin D.N) (o : SampleDomain) :
    algClosureZMod p.1.P × D.ResiduePair i.1 :=
  (p.1.ι (D.coarseLift X i o), D.fineDigits X i o)

def modularPair (X : κ × Fin D.N → SampleDomain → ResidueVector w.D commonModulus) (i : κ × Fin D.N) (o : SampleDomain) : ResidueVector w.D D.N₀ × D.ResiduePair i.1 :=
  (coordReduce (w.galoisConjugateBasis 1) D.N₀ (D.coarseLift X i o), D.fineDigits X i o)

def jointPartitionElement (X : κ × Fin D.N → SampleDomain → ResidueVector w.D commonModulus) : w.W.M.F := partitionValue w.W fun o i => D.modularPair X i o

open Classical in
def primeComponent (X : κ × Fin D.N → SampleDomain → ResidueVector w.D commonModulus) (p : Place2 L) : w.W.M.F :=
  if p ∈ D.Ps then mixRows w.W (D.residuePair2 X p) (fun i => (D.s i.1 p).toNNReal) else D.a₂.toNNReal • D.jointPartitionElement X

open Classical in
def ν (X : κ × Fin D.N → SampleDomain → ResidueVector w.D commonModulus) : w.LocalPointData := localPointOfFamily (D.Ps ∪ D.P₂) (D.primeComponent X)

end CompositeModulusData
end ZeroEstimates.Field.Quantitative2
