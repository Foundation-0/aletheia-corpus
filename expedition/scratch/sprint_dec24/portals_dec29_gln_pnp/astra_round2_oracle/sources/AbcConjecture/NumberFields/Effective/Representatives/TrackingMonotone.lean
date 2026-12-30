import AbcConjecture.NumberFields.Effective.Representatives.StatementPrerequisites
import AbcConjecture.Foundations.JetTheory.Lifts.Averaging.FiberAtSix
import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering

namespace AbcNumberFields.E.Rep.RepresentativeProofs.TrackingLemmas
open AbcFoundations AbcNumberFields.E AbcNumberFields.E.Rep

theorem trkMono : TrackingMono := by
  intro A d n S σ _ _ Z w y e p m e' p' m' h he hp hm
  obtain ⟨B, hB, h⟩ := h
  exact ⟨B, hB.trans hm, fun P hP hPB E hE => (h P hP hPB E ⟨hE.1, hE.2.trans hp⟩).trans he⟩

theorem trkCtr : TrackingCentred := by
  intro A d n S σ _ _ Z w y e p m h
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP hPB E hE => ?_⟩
  rw [AbcFoundations.JetTheory.Lift.reduction_center₂]
  exact (Fil.dist_centered_le₂ (show AbcFoundations.mass ((A.res P).M.Sub Unit) = 1 from (A.res P).mass) _ _).trans (h P hP hPB E hE)

theorem trkOff (hV : VarTop) : TrackingOffProbability := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hatOff, _, _, _, _, _, offSymm, _⟩ := hV
  intro A d n S σ _ _ Z w y e p m Z' π h hoff
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP hPB E hE => h P hP hPB E ?_⟩
  have := hatOff _ Z' Z E (p - π) π hE (offSymm Z Z' π hoff)
  rwa [sub_add_cancel] at this

theorem trkNear : TrackingNear := by
  intro A d n S σ _ _ Z w y e p m y' e' h hy
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP hPB E hE => ?_⟩
  have h1 : dist (A.reduceFiltration P y') (A.reduceFiltration P y) ≤ dist y' y := by
    simpa using (Arith.lipschitz_reduceFil (A := A) P).dist_le_mul y' y
  linarith [dist_triangle (A.reduceFiltration P y') (A.reduceFiltration P y) (w P E), h P hP hPB E hE]

theorem trkCongr : TrackingCongr := by
  intro A d n S σ _ _ Z w y e p m w' e' h hw
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, fun P hP hPB E hE => ?_⟩
  linarith [dist_triangle (A.reduceFiltration P y) (w P E) (w' P E), h P hP hPB E hE, hw P hP E hE.1]

theorem trkMono_of : TrackingMonoOf := fun _ _ => trkMono
theorem trkCtr_of : TrackingCentredOf := fun _ _ => trkCtr
theorem trkOff_of : TrackingOffProbabilityOf := fun hV _ => trkOff hV
theorem trkNear_of : TrackingNearOf := fun _ _ => trkNear
theorem trkCongr_of : TrackingCongrOf := fun _ _ => trkCongr

end AbcNumberFields.E.Rep.RepresentativeProofs.TrackingLemmas
