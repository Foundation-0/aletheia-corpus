module

public import AbcConjecture.Foundations.Places.Folner.Limit
public import AbcConjecture.Foundations.Places.Folner.Powers

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
set_option warn.classDefReducibility false
universe u

theorem PModel.exists_full (P : PModel) : Nonempty Full := by
  obtain ⟨W, hW, pow⟩ := exists_folner
  have h𝒰 : (hyperfilter ℕ : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  obtain ⟨J, Δ, hl⟩ := P.exists_wordLim W (hyperfilter ℕ)
  have h := hl.isModel h𝒰 hW
  obtain ⟨M, F, r, gen⟩ := h.exists_rep isLeveledPartitionPartyClass_plus
  exact ⟨⟨⟨J, Δ, M, F, h, r, gen, hl.prod h𝒰 hW r, hl.add h𝒰 hW r, hl.lift h𝒰 hW r, hl.lift_dist h𝒰 hW r⟩,
    hl.normal h𝒰 hW r, (pow P _ J Δ h𝒰 hl).1, (pow P _ J Δ h𝒰 hl).2⟩⟩

end AbcFoundations
