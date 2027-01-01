import WallTransfer

/-!
# Failure of regularity from a single visit
-/

open OAI.Analysis.VectorCalculus
open scoped OAI.Analysis.NormEstimates

noncomputable section
namespace OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.CubeTransfer
open scoped Analysis.NormEstimates.FastNormed Analysis.VectorCalculus.FastVector
  Analysis.HeatKernel.FastLp Analysis.Fourier.WeightedSobolev.FastSob FastSpace
open Set Filter Topology _root_.MeasureTheory

variable {A ι F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {m : Charts A} {q : ι → Path4 →ₗ[ℝ] F} {C : ℝ}
variable {K : Set E} {δ : ℝ}

/-- The time-zero norm at a visit is bounded away from zero. -/
theorem Charts.norm_at_visit (hK : ∀ Y ∈ K, 2*δ ≤ ‖Y‖) (a : A)
    (ha : m.nearPose K (δ/2) a) (hd : 0 < δ) :
    δ ≤ ‖m.free a zeroTick‖ := by
  obtain ⟨Y,hY,near⟩ := ha
  rw [dist_eq_norm] at near
  have e := ((m.free a - freeHeat Y).norm_coe_le_norm zeroTick).trans near
  change ‖m.free a zeroTick - freeHeat Y zeroTick‖ ≤ _ at e
  rw [freeHeat_zero, norm_sub_rev] at e
  have u := norm_add_le (Y-m.free a zeroTick) (m.free a zeroTick)
  rw [sub_add_cancel] at u
  linarith only [hK Y hY, e, u, hd]

set_option maxHeartbeats 1200000 in
/-- An input in this tube cannot be the start of a regular evolution.
All constants are fixed before the root is chosen. -/
theorem WallLaws.no_sustained (L : WallLaws m q C) (h : UniformReturn K) :
    ∃ ε > (0:ℝ), ∃ η > (0:ℝ), ∀ root : A,
      m.error root < ε → m.nearPose K η root → ¬m.sustained root := by
  obtain ⟨δ,hd,hs,hK,go⟩ := parameters h C L.Cpos
  obtain ⟨ε,he,step⟩ := L.uniform h.2.1 hd hs go
  refine ⟨ε,he,δ/2,half_pos hd,?_⟩
  rintro root low near ⟨S,start,M,cap,hnext⟩
  have repeat_visit (k : ℕ) : ∃ a ∈ S, m.error a < ε ∧
      m.nearPose K (δ/2) a ∧ M a ≤ (1/2:ℝ)^k * M root := by
    induction k with
    | zero => exact ⟨root,start,low,near,by simp⟩
    | succ n ih =>
      obtain ⟨a,ha,ea,pose,ba⟩ := ih
      obtain ⟨d,small,u,hu,Y,hY,matchY⟩ := step a ea pose
      obtain ⟨v,hv,b,hb,zoom,eb,bb⟩ := hnext a ha d small
      have eq := L.uniqueness a d u v hu hv
      refine ⟨b,hb,eb.trans_lt ea,⟨Y,hY,?_⟩,?_⟩
      · rw [zoom, ← eq]
        exact matchY
      · rw [pow_succ]
        linarith only [ba,bb]
  have lim : Tendsto (fun k : ℕ => (1/2:ℝ)^k * M root) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
        (by norm_num : (1/2:ℝ) < 1)).mul_const (M root)
  obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds hd)).exists
  obtain ⟨a,ha,_,p,b⟩ := repeat_visit k
  exact (not_lt.mpr (((Charts.norm_at_visit hK a p hd).trans (cap a ha)).trans b)) hk

#print axioms Charts.norm_at_visit
#print axioms WallLaws.no_sustained

end OAI.MathematicalPhysics.NavierStokes.ReturningProfiles.CubeTransfer
end
