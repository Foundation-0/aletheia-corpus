module

public import AbcConjecture.Foundations.Places.Pointed.ProductLaw

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

theorem ModelOn.exists_pModel (m : ModelOn Name) : Nonempty PModel :=
  let ⟨J, Δ, hJ, h⟩ := m.exists_pointed
  let ⟨M, F, r, gen⟩ := h.exists_rep isLeveledPartitionPartyClass_plus
  ⟨⟨J, Δ, M, F, h, r, gen, hJ.prod h r, hJ.add h r, hJ.lift h r, hJ.lift_dist h r⟩⟩

end AbcFoundations
