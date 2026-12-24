/- Reading edition
Defines GrowthActionCompatibility.Lift (level j+1) by admissible γ, polar equivariance,
q ≤ ϱ•partitionValue, G.up pairing, O.inducedMap formula, and ControlledApprox.
-/

module

public import P.PrimeCoordinates.G.GrowthActionCompatibilityExistence

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
open MetricCone CompleteCATZeroSpace
variable {p : ℕ} [Fact p.Prime] {W : ResidueClosureModel p} {j : ℕ} {D : WeightedSupportSystem W} {η l : ℝ} {G : LevelFunction W j}

structure GrowthActionCompatibility.Lift (O : GrowthActionCompatibility D η l G) (ϱ : ℝ≥0) (γ : ℝ → ℝ≥0) (q : LevelFunction W (j + 1)) : Prop where
  admissible_weight : isAdmissibleWeight p γ
  symmetric2 : EquivariantPolarFamily q
  le : Le q fun E => ϱ • partitionValue W E
  gramUp : ∀ L, Uniform2 L → pairing2 (q L) (G.up (j + 1) L) = ϱ * (j * windowLogWidth η)
  inducedMap_basisZero_eq : O.inducedMap (q (evenLinearForm (basisVector 0))) = ϱ • O.G' (basisVector 0) ⊞₂ O.Z.F γ (Finsupp.single 0 1)
  controlled_approx : ∀ L, Uniform2 L → ControlledApprox (prefixPartitionSum W (j + 1) L) (q L) (transitionDigitSum D η l j ϱ γ L)

end AuxiliaryTheory.PrimeCoordinates
