/- Reading edition
Defines log‑weighted distance and pairing sums over a local point support, an entropy
scale √(H(τ) + τT), and a weighted combination of partition elements.
-/

module
public import P.AuxiliaryBounds.P.PrimeWeightingsAndDigitCones

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ZeroEstimates
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates AuxiliaryTheory.MetricCone

def supportWeight {A : ArithmeticModel} (ν : ArithmeticModel.LocalPointData A) : ℝ := ∑ ℓ ∈ ν.supp, Real.log ℓ * dist (ν.n ℓ) ImportedChain.o

def weightedSum8 {A : ArithmeticModel} (ν : ArithmeticModel.LocalPointData A) (y : A.M.F) : ℝ := ∑ ℓ ∈ ν.supp, Real.log ℓ * (A.pl ℓ).b y (ν.n ℓ)

def entropyScale (τ T : ℝ) : ℝ := √(Real.binEntropy τ + τ * T)

def mixRows {K : Type} [Field K] (W : EquivariantModel K) {ι : Type} [Fintype ι] {Γ : ι → Type} (Z : ∀ j, SampleDomain → Γ j)
    (t : ι → ℝ≥0) : W.M.F :=
  coneSum Finset.univ fun j => t j • partitionValue W (Z j)

end ZeroEstimates
