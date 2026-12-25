import Conjectures.PlanarPathPairableRoutingDefs

namespace PlanarPathPairableFourRouting

set_option maxHeartbeats 1000000 in
theorem step12 (S D : V → V → ℕ) (h : Inv S D) (hD : 0 < D 1 2) :
    ∃ p : List V, p.Nodup ∧ p.head? = some 1 ∧ p.getLast? = some 2 ∧
      (∀ u v, u ≠ v → edgeUse p u v ≤ S u v) ∧ Inv (upd S p) (updD D 1 2) := by
  have hcp := (⟨h.ci, h.p0, h.p1, h.p2, h.p3⟩ : CP (S 0 1) (S 0 2) (S 0 3) (S 1 2) (S 1 3) (S 2 3) (D 0 1) (D 0 2) (D 0 3) (D 1 2) (D 1 3) (D 2 3))
  have sy1 := h.symS 1 0
  have sy2 := h.symS 2 0
  have sy3 := h.symS 3 0
  have sy4 := h.symS 2 1
  have sy5 := h.symS 3 1
  have sy6 := h.symS 3 2
  have dy1 := h.symD 1 0
  have dy2 := h.symD 2 0
  have dy3 := h.symD 3 0
  have dy4 := h.symD 2 1
  have dy5 := h.symD 3 1
  have dy6 := h.symD 3 2
  unfold CP CI at hcp
  have core := coreStep (S 1 2) (S 1 0) (S 1 3) (S 2 0) (S 2 3) (S 0 3) (D 1 2) (D 1 0) (D 1 3) (D 2 0) (D 2 3) (D 0 3) (by unfold CP CI; omega) hD
  clear hcp
  rcases core with ⟨k1, hc⟩ | ⟨k1, k2, hc⟩ | ⟨k1, k2, hc⟩ | ⟨k1, k2, k3, hc⟩ | ⟨k1, k2, k3, hc⟩ <;> unfold CP CI at hc
  · refine ⟨[1,2], by decide, rfl, rfl, ?_, inv_upd h [1,2] 1 2 ?_⟩
    · refine le_of_atoms h.symS _ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [edgeUse]; all_goals omega)
    · unfold CP CI; simp [upd, updD, edgeUse]; all_goals omega
  · refine ⟨[1,0,2], by decide, rfl, rfl, ?_, inv_upd h [1,0,2] 1 2 ?_⟩
    · refine le_of_atoms h.symS _ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [edgeUse]; all_goals omega)
    · unfold CP CI; simp [upd, updD, edgeUse]; all_goals omega
  · refine ⟨[1,3,2], by decide, rfl, rfl, ?_, inv_upd h [1,3,2] 1 2 ?_⟩
    · refine le_of_atoms h.symS _ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [edgeUse]; all_goals omega)
    · unfold CP CI; simp [upd, updD, edgeUse]; all_goals omega
  · refine ⟨[1,0,3,2], by decide, rfl, rfl, ?_, inv_upd h [1,0,3,2] 1 2 ?_⟩
    · refine le_of_atoms h.symS _ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [edgeUse]; all_goals omega)
    · unfold CP CI; simp [upd, updD, edgeUse]; all_goals omega
  · refine ⟨[1,3,0,2], by decide, rfl, rfl, ?_, inv_upd h [1,3,0,2] 1 2 ?_⟩
    · refine le_of_atoms h.symS _ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [edgeUse]; all_goals omega)
    · unfold CP CI; simp [upd, updD, edgeUse]; all_goals omega

set_option maxHeartbeats 1000000 in
theorem step13 (S D : V → V → ℕ) (h : Inv S D) (hD : 0 < D 1 3) :
    ∃ p : List V, p.Nodup ∧ p.head? = some 1 ∧ p.getLast? = some 3 ∧
      (∀ u v, u ≠ v → edgeUse p u v ≤ S u v) ∧ Inv (upd S p) (updD D 1 3) := by
  have hcp := (⟨h.ci, h.p0, h.p1, h.p2, h.p3⟩ : CP (S 0 1) (S 0 2) (S 0 3) (S 1 2) (S 1 3) (S 2 3) (D 0 1) (D 0 2) (D 0 3) (D 1 2) (D 1 3) (D 2 3))
  have sy1 := h.symS 1 0
  have sy2 := h.symS 2 0
  have sy3 := h.symS 3 0
  have sy4 := h.symS 2 1
  have sy5 := h.symS 3 1
  have sy6 := h.symS 3 2
  have dy1 := h.symD 1 0
  have dy2 := h.symD 2 0
  have dy3 := h.symD 3 0
  have dy4 := h.symD 2 1
  have dy5 := h.symD 3 1
  have dy6 := h.symD 3 2
  unfold CP CI at hcp
  have core := coreStep (S 1 3) (S 1 0) (S 1 2) (S 3 0) (S 3 2) (S 0 2) (D 1 3) (D 1 0) (D 1 2) (D 3 0) (D 3 2) (D 0 2) (by unfold CP CI; omega) hD
  clear hcp
  rcases core with ⟨k1, hc⟩ | ⟨k1, k2, hc⟩ | ⟨k1, k2, hc⟩ | ⟨k1, k2, k3, hc⟩ | ⟨k1, k2, k3, hc⟩ <;> unfold CP CI at hc
  · refine ⟨[1,3], by decide, rfl, rfl, ?_, inv_upd h [1,3] 1 3 ?_⟩
    · refine le_of_atoms h.symS _ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [edgeUse]; all_goals omega)
    · unfold CP CI; simp [upd, updD, edgeUse]; all_goals omega
  · refine ⟨[1,0,3], by decide, rfl, rfl, ?_, inv_upd h [1,0,3] 1 3 ?_⟩
    · refine le_of_atoms h.symS _ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [edgeUse]; all_goals omega)
    · unfold CP CI; simp [upd, updD, edgeUse]; all_goals omega
  · refine ⟨[1,2,3], by decide, rfl, rfl, ?_, inv_upd h [1,2,3] 1 3 ?_⟩
    · refine le_of_atoms h.symS _ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [edgeUse]; all_goals omega)
    · unfold CP CI; simp [upd, updD, edgeUse]; all_goals omega
  · refine ⟨[1,0,2,3], by decide, rfl, rfl, ?_, inv_upd h [1,0,2,3] 1 3 ?_⟩
    · refine le_of_atoms h.symS _ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [edgeUse]; all_goals omega)
    · unfold CP CI; simp [upd, updD, edgeUse]; all_goals omega
  · refine ⟨[1,2,0,3], by decide, rfl, rfl, ?_, inv_upd h [1,2,0,3] 1 3 ?_⟩
    · refine le_of_atoms h.symS _ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [edgeUse]; all_goals omega)
    · unfold CP CI; simp [upd, updD, edgeUse]; all_goals omega

set_option maxHeartbeats 1000000 in
theorem step23 (S D : V → V → ℕ) (h : Inv S D) (hD : 0 < D 2 3) :
    ∃ p : List V, p.Nodup ∧ p.head? = some 2 ∧ p.getLast? = some 3 ∧
      (∀ u v, u ≠ v → edgeUse p u v ≤ S u v) ∧ Inv (upd S p) (updD D 2 3) := by
  have hcp := (⟨h.ci, h.p0, h.p1, h.p2, h.p3⟩ : CP (S 0 1) (S 0 2) (S 0 3) (S 1 2) (S 1 3) (S 2 3) (D 0 1) (D 0 2) (D 0 3) (D 1 2) (D 1 3) (D 2 3))
  have sy1 := h.symS 1 0
  have sy2 := h.symS 2 0
  have sy3 := h.symS 3 0
  have sy4 := h.symS 2 1
  have sy5 := h.symS 3 1
  have sy6 := h.symS 3 2
  have dy1 := h.symD 1 0
  have dy2 := h.symD 2 0
  have dy3 := h.symD 3 0
  have dy4 := h.symD 2 1
  have dy5 := h.symD 3 1
  have dy6 := h.symD 3 2
  unfold CP CI at hcp
  have core := coreStep (S 2 3) (S 2 0) (S 2 1) (S 3 0) (S 3 1) (S 0 1) (D 2 3) (D 2 0) (D 2 1) (D 3 0) (D 3 1) (D 0 1) (by unfold CP CI; omega) hD
  clear hcp
  rcases core with ⟨k1, hc⟩ | ⟨k1, k2, hc⟩ | ⟨k1, k2, hc⟩ | ⟨k1, k2, k3, hc⟩ | ⟨k1, k2, k3, hc⟩ <;> unfold CP CI at hc
  · refine ⟨[2,3], by decide, rfl, rfl, ?_, inv_upd h [2,3] 2 3 ?_⟩
    · refine le_of_atoms h.symS _ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [edgeUse]; all_goals omega)
    · unfold CP CI; simp [upd, updD, edgeUse]; all_goals omega
  · refine ⟨[2,0,3], by decide, rfl, rfl, ?_, inv_upd h [2,0,3] 2 3 ?_⟩
    · refine le_of_atoms h.symS _ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [edgeUse]; all_goals omega)
    · unfold CP CI; simp [upd, updD, edgeUse]; all_goals omega
  · refine ⟨[2,1,3], by decide, rfl, rfl, ?_, inv_upd h [2,1,3] 2 3 ?_⟩
    · refine le_of_atoms h.symS _ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [edgeUse]; all_goals omega)
    · unfold CP CI; simp [upd, updD, edgeUse]; all_goals omega
  · refine ⟨[2,0,1,3], by decide, rfl, rfl, ?_, inv_upd h [2,0,1,3] 2 3 ?_⟩
    · refine le_of_atoms h.symS _ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [edgeUse]; all_goals omega)
    · unfold CP CI; simp [upd, updD, edgeUse]; all_goals omega
  · refine ⟨[2,1,0,3], by decide, rfl, rfl, ?_, inv_upd h [2,1,0,3] 2 3 ?_⟩
    · refine le_of_atoms h.symS _ ?_ ?_ ?_ ?_ ?_ ?_ <;> (simp [edgeUse]; all_goals omega)
    · unfold CP CI; simp [upd, updD, edgeUse]; all_goals omega


end PlanarPathPairableFourRouting
