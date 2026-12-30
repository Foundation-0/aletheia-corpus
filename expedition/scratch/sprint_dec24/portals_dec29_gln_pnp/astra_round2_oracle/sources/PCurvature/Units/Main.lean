import PCurvature.Units.GeometricArrays.Main
import PCurvature.Units.Eigenvalues.Main
import PCurvature.Units.ScalarEquation.Main

namespace PCurvatureTheory
open Diag

theorem units : Units := by
  intro F _ _ ι _ _ S _ _ tame
  obtain ⟨p₀, h⟩ := Filter.eventually_atTop.1 (geo_crystal tame)
  refine ⟨p₀, 1, one_ne_zero, fun p _ hp _ f T hT Φ n hn α hα a ha b hb => ?_⟩
  have geo := h p hp f T hT Φ
  refine Eigen.ratio_mem hn hα Φ (fun i j => (geo i j).1) ?_ ha hb
  rw [RingHom.map_det]
  exact .det fun i j => (geo i j).2

end PCurvatureTheory
