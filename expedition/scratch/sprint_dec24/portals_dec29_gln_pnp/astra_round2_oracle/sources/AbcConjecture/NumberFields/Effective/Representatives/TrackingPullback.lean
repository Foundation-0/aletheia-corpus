import AbcConjecture.NumberFields.Effective.Representatives.StatementPrerequisites

namespace AbcNumberFields.E.Rep.RepresentativeProofs.TrackingPullback
open AbcNumberFields.E AbcNumberFields.E.Rep

theorem trkPull_of : TrackingPullbackOf := by
  intro hV _ A d n S σ _ _ τ _ _ Z Y v y e p m m' Φ hT hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP hPB E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  · rw [Finset.mem_union, not_or] at hPB
    obtain ⟨hs, hc⟩ := hM P hP hPB.2
    exact hT P hP hPB.1 _ (hH _ Z E p Y (Φ P) hE hs hc)

end AbcNumberFields.E.Rep.RepresentativeProofs.TrackingPullback
