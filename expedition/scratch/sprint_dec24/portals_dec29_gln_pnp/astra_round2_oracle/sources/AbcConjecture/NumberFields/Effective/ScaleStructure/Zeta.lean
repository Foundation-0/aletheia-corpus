import AbcConjecture.NumberFields.Effective.ScaleStructure.IntervalPrimes

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace AbcNumberFields.E.ScaleData
open AbcFoundations AbcFoundations.Heights AbcFoundations.Heights.LiftSum HCone

theorem levZeta : LevZeta := by
  intro A d n W P hP
  have hJ : (0 : ℝ) ≤ W.J := by linarith [W.hBig.J_ge]
  obtain ⟨-, h, h'⟩ := bounds_of_mem_windowPrimes hJ hP
  obtain ⟨𝒥, h𝒥, -⟩ := W.tiled.jets
  have eq := (h𝒥 P h h').2
  have B := W.beside P h h'
  refine ⟨?_, B.exact, fun E a hE => ?_, fun E a β hE => ?_⟩
  · rw [eq]
    exact isZeta_tile (𝒥 P h h') (lamOf W.b W.J) (eta_mem W.tiled.large) fun x hx =>
      ⟨(W.tiled.mem x hx).1, (W.tiled.mem x hx).2.trans (by exact_mod_cast le_lamOf)⟩
  · refine (B.near E a hE).trans (le_of_eq ?_)
    simp only [ScaleData.eXW]
    push_cast
    ring
  · rw [eq]
    exact (𝒥 P h h').unit E _ β hE

end AbcNumberFields.E.ScaleData
