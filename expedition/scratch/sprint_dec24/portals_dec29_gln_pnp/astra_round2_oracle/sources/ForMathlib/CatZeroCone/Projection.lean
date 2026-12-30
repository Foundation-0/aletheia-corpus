import ForMathlib.CatZeroCone.Basic

open Set Filter Topology EuclideanCone NNReal

namespace CatZeroCone.IsConvex

variable {X : Type*} [CatZeroCone X] {K : Set X} {φ : X → ℝ}
  (convex : IsConvex K) (closed : IsClosed K) (nonempty : K.Nonempty)
include convex closed nonempty

section

variable (continuous : Continuous φ) (bounded : BddBelow (φ '' K))
  (strong : ∀ x y, ∀ a b : ℝ≥0, a + b = 1 →
    φ (a • x ∔ b • y) ≤ a * φ x + b * φ y - a * b * dist x y ^ 2)
include continuous bounded strong

theorem exists_isMinOn : ∃ p ∈ K, IsMinOn φ K p := by
  have least := isGLB_csInf (nonempty.image φ) bounded
  set r := sInf (φ '' K)
  obtain ⟨s, s_anti, -, s_lim, values⟩ := least.exists_seq_antitone_tendsto (nonempty.image φ)
  choose u u_mem u_eq using values
  have cauchy : CauchySeq u := by
    refine cauchySeq_of_le_tendsto_0' (fun k => √(4 * (s k - r))) (fun k k' le => ?_)
      (by simpa using ((s_lim.sub_const r).const_mul 4).sqrt)
    have mem := convex _ (u_mem k) _ (u_mem k') _ _ (add_halves 1)
    have middle : r ≤ (s k + s k') / 2 - dist (u k) (u k') ^ 2 / 4 := by
      grw [least.1 (mem_image_of_mem φ mem), strong _ _ _ _ (add_halves 1), u_eq, u_eq]
      exact le_of_eq (by push_cast; ring)
    exact Real.le_sqrt_of_sq_le (by linarith [s_anti le])
  obtain ⟨p, lim⟩ := cauchySeq_tendsto_of_complete cauchy
  have value : φ p = r := tendsto_nhds_unique (((continuous.tendsto p).comp lim).congr u_eq) s_lim
  exact ⟨p, closed.mem_of_tendsto lim (.of_forall u_mem),
    fun y hy => value.trans_le (least.1 (mem_image_of_mem φ hy))⟩

theorem exists_add_dist_sq_le : ∃ p ∈ K, ∀ y ∈ K, φ p + dist p y ^ 2 ≤ φ y := by
  obtain ⟨p, hp, least⟩ := convex.exists_isMinOn closed nonempty continuous bounded strong
  refine ⟨p, hp, fun y hy => ?_⟩
  have growth : Tendsto (fun b : ℝ≥0 => φ p + (1 - b) * dist p y ^ 2) (𝓝[>] 0)
      (𝓝 (φ p + dist p y ^ 2)) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by simp)).mono_left nhdsWithin_le_nhds
  refine le_of_tendsto growth (mem_of_superset (Ioc_mem_nhdsGT one_pos) fun b hb => ?_)
  have sum := tsub_add_cancel_of_le hb.2
  have near : φ p ≤ (1 - b) * φ p + b * φ y - (1 - b) * b * dist p y ^ 2 := by
    grw [← NNReal.coe_one, ← NNReal.coe_sub hb.2, ← strong _ _ _ _ sum]
    exact least (convex p hp y hy _ _ sum)
  exact le_of_mul_le_mul_left (by linarith) (NNReal.coe_pos.2 hb.1)

end

theorem exists_nearest (x : X) : ∃ p ∈ K, ∀ y ∈ K, dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 :=
  convex.exists_add_dist_sq_le closed nonempty (by fun_prop)
    ⟨0, forall_mem_image.2 fun _ _ => sq_nonneg _⟩ fun y z _ _ sum =>
      dist_combination_sq_le sum x y z

end CatZeroCone.IsConvex
