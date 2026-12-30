module
public import AbcConjecture.NumberFields.ThetaHeights.FaltingsThetaComparison.Presentations.NormalizedForm

@[expose] public section

namespace AbcNumberFields.ThetaHeights

theorem canonicalIdentityExistsOf_holds : CanonicalIdentityExistsOf := by
  intro hrat hdesc g
  obtain ⟨M₀, hM₀, h⟩ := hrat g
  refine ⟨M₀, hM₀, fun M hM hdvd τ hτ I b hb hW => ?_⟩
  obtain ⟨A, B, d, e, hA, hB, hid, z, hBz, hWz⟩ := h M hM hdvd τ hτ I b hb hW
  obtain ⟨A', B', hA'K, hB'K, hA', hB', hid', hB'z⟩ :=
    hdesc g M hM τ hτ I b A B d e hA hB hid z hBz hWz
  exact ⟨A', B', d, e, hA'K, hB'K, hA', hB', hid', z, hB'z, hWz⟩

end AbcNumberFields.ThetaHeights
