/- Reading edition
Forms copy sums indexed by levels and Galois elements from approximant families, and lists
the admissible scale conditions involving the base prime, basis cardinality, tolerance and
growth parameters.
-/

module
public import P.AuxiliaryBounds.A.ApproximantFamilyMonotonicity
public import P.AuxiliaryBounds.V.VanishingLiftWitnessScales
public import P.AuxiliaryBounds.I.ImportedChainOfRectangles
public import P.ZeroEstimates.R.RecursiveModulusLiftSetup

namespace AuxiliaryTheory.AuxiliaryBounds
end AuxiliaryTheory.AuxiliaryBounds
open AuxiliaryTheory.AuxiliaryBounds

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace ZeroEstimates.Field.ChainGluingData
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates MetricCone ZeroEstimates.Field.Quantitative2

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable (w : ZeroEstimates.Field.Quantitative2.Setup2 L) {sc : InfiniteDepthScaling} (G : ChainGluingData (w.galoisConjugateBasis 1) w.supportedSet) {G₀ e₀ ε₀ : ℝ}
  (a : ℕ → (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0)

def exists_renaming_shift_digit (J : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.RationalApproximantFamily sc.ω τ' (G.stepModulus k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  coneSum (Finset.range G.n ×ˢ Finset.univ) fun indexAut2 => (J (G.n - indexAut2.1) indexAut2.1 indexAut2.2).Y (G.X indexAut2.1)

def reducedCopySum (J : ∀ r k (τ' : L ≃ₐ[ℚ] L), w.RationalApproximantFamily sc.ω τ' (G.M k) sc.n (a r τ') G₀ G₀ e₀ sc.τ ε₀) : w.W.M.F :=
  coneSum (Finset.range G.n ×ˢ Finset.univ) fun indexAut2 =>
    (J (G.n - indexAut2.1) indexAut2.1 indexAut2.2).Y fun o => coordReduce (w.galoisConjugateBasis 1) (G.M indexAut2.1) (G.largeRecursionAtLevel indexAut2.1 o)

structure AdmissibleScale (c : ℕ) (sc : InfiniteDepthScaling) (g : ExtendedGridPoint) (p₀ : Place2 L) (τ₀ τ₁ : L ≃ₐ[ℚ] L) (G₀ e₀ ε₀ : ℝ) : Prop where
  compat13 : w.HasBalancedWitness c sc g
  hPEqQ : p₀.1.P = G.q₀
  hIotaVanish : ∀ k < G.n, p₀.1.ι (activeAutomorphism G.n τ₀ τ₁ (G.n - 1 - k) • G.π k) = 0
  hLogQBound5 : ((G.q₀ : ℕ) : ℝ) ≤ sc.T
  levelLe : G.n ≤ sc.n + 1
  card_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) ≤ sc.T
  hPowerLower5 : sc.T ^ c ≤ (G.u : ℝ)
  ratio_le_tau : 8 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) / G.u ≤ sc.τ
  local_witness : ∀ P ∈ sc.ω.S,
    4 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ((P : ℕ) : ℝ) ^ sc.n / (G.topModulus : ℝ) ≤ sc.τ / 8
  hScaleLeModulusPow : sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (G.topModulus : ℝ)
  size_le : ((G.n : ℝ) + 2) * (Fintype.card w.D : ℝ) * Real.log ((G.S * G.u * G.B₀ * G.topModulus : ℕ) : ℝ) ≤ sc.T
  hEZeroPos : 0 < e₀
  share : ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * ε₀ + sc.e / 2 ≤ 1 / 10
  hScaledErrorLe2 : 60 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * e₀ ≤ sc.e
  hOneLeGZero : 1 ≤ G₀
  hLogRatioLeT2 : Real.log (G₀ / e₀) ≤ sc.T
  hGrowthLeG : 50 * w.supportedSet * (((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ)) ^ 2 * sc.T * G₀ ≤ sc.G
  hErrorBudget2 : 3600 * ((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) * e₀ ≤ sc.e
  hSquareGrowthLeG : (50 * w.supportedSet * (((G.n : ℝ) + 1) * (Fintype.card w.D : ℝ) + 2) ^ 2 * sc.T) ^ 2 * G₀ ≤ sc.G

end ZeroEstimates.Field.ChainGluingData
