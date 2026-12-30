import AbcConjecture.NumberFields.Effective.Representatives.StatementPrerequisites

namespace AbcNumberFields.E.Rep.RepresentativeProofs.TrackingMove
open AbcFoundations AbcFoundations.Heights AbcNumberFields.E AbcNumberFields.E.Rep

theorem trkMvAll_of : TrackingMoveAllOf := by
  intro hV _ A d n S σ _ _ Z w y e p m h hw hL
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hMv, _⟩ := hV
  obtain ⟨B, hB, hT⟩ := h
  refine ⟨B, hB, fun P hP hPB g E hE => ?_⟩
  have hZ : mvF g⁻¹ (mvF g Z) = Z := funext fun α => JetTheory.FreshCopies.varMove_inv_varMove g (Z α)
  have hE' : HatAt ((P : ℕ) ^ n) Z (fun α => variableMap₂ g⁻¹ (E α)) p := by
    have := hMv _ (mvF g Z) E p hE (fun α => (hL α).variableMap₅ g) g⁻¹
    rwa [hZ] at this
  have hEE : (fun α => variableMap₂ g (variableMap₂ g⁻¹ (E α))) = E := funext fun α => by
    simpa using JetTheory.FreshCopies.varMove_inv_varMove g⁻¹ (E α)
  have key := hw P hP (fun α => variableMap₂ g⁻¹ (E α)) g hE'.1
  rw [hEE] at key
  have hred : A.reduceFiltration P (g • y) = g • A.reduceFiltration P y := Arith.reduceFil_move P g y
  rw [← key, hred, dist_smul]
  exact hT P hP hPB _ hE'

theorem trkMv_of : TrackingMoveOf := by
  intro _ _ hA A d n S σ _ _ Z w y e p m g h hw hL
  obtain ⟨B, hB, h'⟩ := hA S Z w y e p m h hw hL
  exact ⟨B, hB, fun P hP hPB E hE => h' P hP hPB g E hE⟩

end AbcNumberFields.E.Rep.RepresentativeProofs.TrackingMove
