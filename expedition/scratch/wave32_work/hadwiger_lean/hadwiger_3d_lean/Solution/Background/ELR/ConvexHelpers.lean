import Solution.Background.SphericalApplications

open Set Metric Topology
open scoped Pointwise

namespace Hadwiger3D

lemma finrank_perp_eq_two (w : S2) : Module.finrank ℝ (Perp w.1) = 2 := by
  have hw_ne : w.1 ≠ 0 := by
    intro h0
    have h1 : ‖w.1‖ = 1 := mem_sphere_zero_iff_norm.mp w.2
    rw [h0, norm_zero] at h1; norm_num at h1
  have hspan : Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3)) = 1 :=
    finrank_span_singleton hw_ne
  have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({w.1} : Set R3))
  have hr3 : Module.finrank ℝ R3 = 3 := finrank_euclideanSpace_fin
  change Module.finrank ℝ (Submodule.span ℝ ({w.1} : Set R3))ᗮ = 2
  omega

end Hadwiger3D

namespace Hadwiger3D.SegmentFreeAux

noncomputable section

/-!
# Convex-Geometric Helpers for the Ewald–Larman–Rogers Theorem (`[ELR70]`, Theorem 2.13)
-/

/-- Local convex-body predicate (definitionally identical to `Hadwiger3D.IsConvexBody`
in `Solution/Section2_Prelims.lean`). -/
def IsBody (K : Set R3) : Prop :=
  IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty

lemma IsBody.isCompact {K : Set R3} (hK : IsBody K) : IsCompact K := hK.1

lemma IsBody.convex {K : Set R3} (hK : IsBody K) : Convex ℝ K := hK.2.1

lemma IsBody.interior_nonempty {K : Set R3} (hK : IsBody K) : (interior K).Nonempty := hK.2.2

lemma IsBody.translate {K : Set R3} (hK : IsBody K) (b : R3) :
    IsBody ((fun x => x + b) '' K) := by
  let f : R3 ≃ₜ R3 := Homeomorph.addRight b
  have hf : (fun x => x + b) = f := rfl
  refine ⟨hK.isCompact.image f.continuous, ?_, ?_⟩
  · simpa [Set.image_id, add_comm] using hK.convex.translate b
  · rw [hf, ← f.image_interior]
    exact hK.interior_nonempty.image f

lemma IsBody.linear_image {K : Set R3} (hK : IsBody K) (A : R3 ≃L[ℝ] R3) :
    IsBody (A '' K) := by
  refine ⟨hK.isCompact.image A.continuous, hK.convex.linear_image A.toLinearMap, ?_⟩
  change (interior (A.toHomeomorph '' K)).Nonempty
  rw [← A.toHomeomorph.image_interior]
  exact hK.interior_nonempty.image A.toHomeomorph

/-- Local support function (definitionally identical to `Hadwiger3D.supportFn`
in `Solution/Section2_Prelims.lean`). -/
def suppFn (C : Set R3) (u : R3) : ℝ :=
  sSup ((fun x : R3 => inner ℝ x u) '' C)

lemma inner_le_suppFn {C : Set R3} (hC : IsCompact C) {x : R3} (hx : x ∈ C) (u : R3) :
    inner ℝ x u ≤ suppFn C u :=
  le_csSup ((hC.image (continuous_id.inner continuous_const)).bddAbove) (mem_image_of_mem _ hx)

/-- Local segment-free predicate (definitionally identical to `Hadwiger3D.IsSegmentFree`
in `Solution/Section2_Prelims.lean`). -/
def SegFree (K : Set R3) (ξ : R3) : Prop :=
  ∀ a ∈ frontier K, ∀ b ∈ frontier K, a ≠ b →
    segment ℝ a b ⊆ frontier K → ¬ ∃ t : ℝ, b - a = t • ξ

/-- Local set of segment-free directions on `S²` (definitionally identical to
`Hadwiger3D.segmentFreeDirs` in `Solution/Section2_Prelims.lean`). -/
def segFreeSet (K : Set R3) : Set S2 :=
  {ξ : S2 | SegFree K ξ.1}

section NormedHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma convex_interior_segment_mem {C : Set E} (hconv : Convex ℝ C)
    {p x : E} (hp : p ∈ interior C) (hx : x ∈ C) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • p ∈ interior C := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hp ⊢
  rcases hp with ⟨r, hr, hball⟩
  refine ⟨t * r, mul_pos ht0 hr, fun y hy => ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hy
  let z : E := p + t⁻¹ • (y - ((1 - t) • x + t • p))
  have hz_ball : z ∈ Metric.ball p r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : z - p = t⁻¹ • (y - ((1 - t) • x + t • p)) := by simp [z]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0)]
    calc
      t⁻¹ * ‖y - ((1 - t) • x + t • p)‖ < t⁻¹ * (t * r) :=
        mul_lt_mul_of_pos_left hy (inv_pos.mpr ht0)
      _ = r := by field_simp
  have hzC : z ∈ C := hball hz_ball
  have hy_eq : y = (1 - t) • x + t • z := by
    simp only [z, smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    abel
  rw [hy_eq]
  exact hconv hx hzC (sub_nonneg.mpr ht1) ht0.le (by ring)

lemma closure_interior_eq_of_convex {C : Set E} (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (hne : (interior C).Nonempty) : closure (interior C) = C := by
  apply Subset.antisymm
  · exact closure_minimal interior_subset hclosed
  · intro x hx
    rcases hne with ⟨p, hp⟩
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t, ht0, ht1, htε⟩ : ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ t * ‖p - x‖ < ε := by
      refine ⟨min 1 (ε / (2 * (‖p - x‖ + 1))), ?_, min_le_left _ _, ?_⟩
      · exact lt_min zero_lt_one (div_pos hε (by positivity))
      · have hle : min 1 (ε / (2 * (‖p - x‖ + 1))) ≤ ε / (2 * (‖p - x‖ + 1)) := min_le_right _ _
        have hpos : (0 : ℝ) < 2 * (‖p - x‖ + 1) := by positivity
        calc
          min 1 (ε / (2 * (‖p - x‖ + 1))) * ‖p - x‖
              ≤ (ε / (2 * (‖p - x‖ + 1))) * ‖p - x‖ :=
                mul_le_mul_of_nonneg_right hle (norm_nonneg _)
          _ < (ε / (2 * (‖p - x‖ + 1))) * (2 * (‖p - x‖ + 1)) := by
                apply mul_lt_mul_of_pos_left _ (div_pos hε hpos)
                linarith [norm_nonneg (p - x)]
          _ = ε := by field_simp
    refine ⟨(1 - t) • x + t • p, convex_interior_segment_mem hconv hp hx ht0 ht1, ?_⟩
    rw [dist_eq_norm]
    have hdiff : x - ((1 - t) • x + t • p) = (-t) • (p - x) := by module
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht0]
    exact htε

lemma frontier_eq_diff_interior_of_isClosed {X : Type*} [TopologicalSpace X] {C : Set X}
    (hclosed : IsClosed C) : frontier C = C \ interior C := by
  rw [frontier, hclosed.closure_eq]

omit [NormedSpace ℝ E] in
lemma exists_closedBall_subset_of_zero_mem_interior {C : Set E} (h0 : (0 : E) ∈ interior C) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : E) r ⊆ C := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0
  rcases h0 with ⟨r, hr, hball⟩
  refine ⟨r / 2, half_pos hr, Subset.trans ?_ hball⟩
  exact Metric.closedBall_subset_ball (half_lt_self hr)

end NormedHelpers

section R3Helpers

lemma exists_supporting_normal_of_frontier {K : Set R3} (hK : IsBody K)
    {x₀ : R3} (hx₀ : x₀ ∈ frontier K) :
    ∃ n : S2, ∀ x ∈ K, inner ℝ n.1 x ≤ inner ℝ n.1 x₀ := by
  have hcomp := hK.isCompact
  have hconv := hK.convex
  have hne := hK.interior_nonempty
  have hx₀_not_int : x₀ ∉ interior K := by
    rw [frontier_eq_diff_interior_of_isClosed hcomp.isClosed] at hx₀
    exact hx₀.2
  obtain ⟨f, hsep⟩ := geometric_hahn_banach_open_point hconv.interior isOpen_interior hx₀_not_int
  let v : R3 := (InnerProductSpace.toDual ℝ R3).symm f
  have hv_apply : ∀ y : R3, f y = inner ℝ v y := by
    intro y; rw [← (InnerProductSpace.toDual ℝ R3).apply_symm_apply f]; rfl
  have hv_ne : v ≠ 0 := by
    intro hv0
    rcases hne with ⟨p, hp⟩
    have hlt := hsep p hp
    rw [hv_apply, hv_apply, hv0, inner_zero_left, inner_zero_left] at hlt
    exact lt_irrefl _ hlt
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let n : R3 := ‖v‖⁻¹ • v
  have hn_norm : ‖n‖ = 1 := by simp [n, norm_smul, inv_mul_cancel₀ hnv.ne']
  refine ⟨⟨n, by simpa [Metric.mem_sphere, dist_zero_right] using hn_norm⟩, ?_⟩
  have hle_int : ∀ y ∈ interior K, inner ℝ n y ≤ inner ℝ n x₀ := by
    intro y hy
    have hlt := hsep y hy
    rw [hv_apply, hv_apply] at hlt
    simp only [n, real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left hlt.le (inv_nonneg.mpr hnv.le)
  have hclosed_le : IsClosed {y : R3 | inner ℝ n y ≤ inner ℝ n x₀} :=
    isClosed_le (continuous_const.inner continuous_id) continuous_const
  intro x hx
  have hx_cl : x ∈ closure (interior K) := by
    rwa [closure_interior_eq_of_convex hcomp.isClosed hconv hne]
  exact closure_minimal hle_int hclosed_le hx_cl

lemma suppFn_eq_of_max {K : Set R3} {n x₀ : R3} (hx₀ : x₀ ∈ K)
    (hmax : ∀ x ∈ K, inner ℝ n x ≤ inner ℝ n x₀) :
    suppFn K n = inner ℝ n x₀ := by
  unfold suppFn
  apply le_antisymm
  · refine csSup_le ⟨inner ℝ x₀ n, x₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only; rw [real_inner_comm n x]; exact hmax x hx
  · refine le_csSup ?_ ⟨x₀, hx₀, real_inner_comm n x₀⟩
    refine ⟨inner ℝ n x₀, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    dsimp only; rw [real_inner_comm n x]; exact hmax x hx

lemma suppFn_pos_of_zero_mem_interior {K : Set R3} (hcomp : IsCompact K)
    (h0 : (0 : R3) ∈ interior K) {n : R3} (hn : n ≠ 0) :
    0 < suppFn K n := by
  rcases exists_closedBall_subset_of_zero_mem_interior h0 with ⟨r, hr, hball⟩
  let x : R3 := (r / ‖n‖) • n
  have hxK : x ∈ K := by
    apply hball
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos hr (norm_pos_iff.mpr hn))]
    have hnn : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
    field_simp; exact le_rfl
  have hle : inner ℝ x n ≤ suppFn K n := inner_le_suppFn hcomp hxK n
  have hval : inner ℝ x n = r * ‖n‖ := by
    simp only [x, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hnn : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
    field_simp
  have hpos : 0 < r * ‖n‖ := mul_pos hr (norm_pos_iff.mpr hn)
  linarith

lemma inner_le_suppFn_left {K : Set R3} (hcomp : IsCompact K) (n : R3) {x : R3} (hx : x ∈ K) :
    inner ℝ n x ≤ suppFn K n := by
  rw [real_inner_comm]
  exact inner_le_suppFn hcomp hx n

end R3Helpers

end

end Hadwiger3D.SegmentFreeAux
