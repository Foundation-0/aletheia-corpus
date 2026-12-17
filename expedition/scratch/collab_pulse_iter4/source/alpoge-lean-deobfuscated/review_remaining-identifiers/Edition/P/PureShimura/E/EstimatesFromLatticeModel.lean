/- Reading edition
Combines the good ring constant bound with a bounded fiber lattice model hypothesis to
derive an estimates statement, enlarging the constant by a fixed amount.
-/

import P.PureShimura.F.FrobeniusFixedSubringGeneration
import P.SpecialPoints.Q.QuantitativeReductionSizeBounds
import P.PureShimura.G.GoodRingConstantBound
import P.PureShimura.C.ChartLiftingAndCosetStatements
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [PureShimuraBounds2.QuantitativeReduction.TenVarPoly]
set_option autoImplicit false
noncomputable section
namespace PureShimura2.FiniteGrowthAlgebra
open Matrix PureShimura2.L
open Transfer4 (WeightedLieData)
variable {n l : ℕ} {H : WeightedLieData n l} {R : Type} [CommRing R]
open SecondAuxIndex (WittMultiIndex IntLatticeAut AdmissibleRing IsRegularCoweight)
open IsLocalRing
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : AuxVar2 l}
variable {p : ℕ} {W : Type} [CommRing W] [IsLocalRing W] {σ : W →+* W}
theorem estimates_from_lattice_model (fiberWitnesses : LatticeModel.boundedFiberWitnesses) : FrobeniusChartsAndTransfer.SubmonoidGenerationCriterion2 := fun s => by
  obtain ⟨c, -, hc⟩ := s.hH.1.exists_good_ring_bound
  refine ⟨c + 17, by omega, ?_⟩
  rintro p e rfl hp k S
  obtain ⟨γ, δ⟩ := hc c le_rfl _ ((frobeniusLiftDatum_of_loc fiberWitnesses e).branchSelector (by omega))
  exact eq_of_generating_elements (frobeniusLiftDatum_of_loc fiberWitnesses e) (by omega) γ δ
end PureShimura2.FiniteGrowthAlgebra
