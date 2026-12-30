module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.NormalizedForm

@[expose] public section

namespace AbcNumberFields.ThetaHeights

theorem cyclotomicInRange_holds : CyclotomicInRange := by
  intro M L _ i ζ hζ x hx
  have hle : levelCyclotomicField M ≤ i.fieldRange :=
    Subfield.closure_le.mpr (Set.singleton_subset_iff.mpr (RingHom.mem_fieldRange.mpr ⟨ζ, hζ⟩))
  obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp (hle hx)
  exact ⟨y, hy⟩

end AbcNumberFields.ThetaHeights
