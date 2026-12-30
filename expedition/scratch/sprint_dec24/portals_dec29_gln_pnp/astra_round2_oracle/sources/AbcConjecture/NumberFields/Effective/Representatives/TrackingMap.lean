import AbcConjecture.NumberFields.Effective.Representatives.StatementPrerequisites

namespace AbcNumberFields.E.Rep.RepresentativeProofs.TrackingMap
open AbcNumberFields.E AbcNumberFields.E.Rep

theorem trkMap : TrackingMap := by
  intro A d n S σ _ _ Z w y e p m f fP hL hc h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP hPB E hE => ?_⟩
  rw [hc P hP]
  exact ((hL P hP).dist_le_mul _ _).trans (by simpa using h P hP hPB E hE)

theorem trkMap_of : TrackingMapOf := fun _ _ => trkMap

end AbcNumberFields.E.Rep.RepresentativeProofs.TrackingMap
