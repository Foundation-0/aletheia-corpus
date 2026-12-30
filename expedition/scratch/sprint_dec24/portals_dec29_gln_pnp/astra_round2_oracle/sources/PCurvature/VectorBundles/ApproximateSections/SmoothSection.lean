import PCurvature.VectorBundles.HolomorphicApproximation
import Mathlib.Geometry.Manifold.PartitionOfUnity
namespace PCurvatureTheory.Near
open Filter Metric Set Topology
open scoped ContDiff
variable {P : Finset ℂ} {α : Type} [Fintype α] {K : Set ℂ} {U : α → Set ℂ}

theorem exists_cutoffs (hK : IsCompact K) (hU : ∀ a, IsOpen (U a)) (cover : K ⊆ ⋃ a, U a) : ∃ ψ : α → ℂ → ℂ, (∀ a, ContDiff ℝ ∞ (ψ a)) ∧
    (∀ a, HasCompactSupport (ψ a)) ∧ (∀ a, tsupport (ψ a) ⊆ U a) ∧ (∀ z, ∑ a, ‖ψ a z‖ ≤ 1) ∧ ∀ z ∈ K, ∀ᶠ t in 𝓝 z, ∑ a, ψ a t = 1 := by
  obtain ⟨K', hK', int, cover⟩ := exists_compact_between hK (isOpen_iUnion hU) cover
  obtain ⟨R, hR⟩ := hK'.isBounded.subset_ball 0
  obtain ⟨ψ, sub⟩ := SmoothPartitionOfUnity.exists_isSubordinate (modelWithCornersSelf ℝ ℂ) hK'.isClosed (U · ∩ ball 0 R)
    (fun a => (hU a).inter isOpen_ball) (by rw [← iUnion_inter]; exact subset_inter cover hR)
  have sub (a) : tsupport (fun z => (ψ a z : ℂ)) ⊆ U a ∩ ball 0 R := (tsupport_comp_subset Complex.ofReal_zero _).trans (sub a)
  refine ⟨fun a z => ψ a z, fun a => Complex.ofRealCLM.contDiff.comp (ψ a).contMDiff.contDiff,
    fun a => isCompact_of_isClosed_isBounded (isClosed_tsupport _) (isBounded_ball.subset ((sub a).trans inter_subset_right)),
    fun a => (sub a).trans inter_subset_left, fun z => ?_, fun z hz => ?_⟩
  · simpa [abs_of_nonneg (ψ.nonneg _ z), finsum_eq_sum_of_fintype] using ψ.sum_le_one z
  · filter_upwards [mem_interior_iff_mem_nhds.1 (int hz)] with t ht
    exact_mod_cast (finsum_eq_sum_of_fintype _).symm.trans (ψ.sum_eq_one ht)

theorem norm_sum_smul_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {c : α → ℂ → ℂ} {v : α → V} {D B : ℝ} {z : ℂ}
    (sub : ∀ a, tsupport (c a) ⊆ U a) (hc : ∑ a, ‖c a z‖ ≤ D) (hB : 0 ≤ B) (h : ∀ a, z ∈ U a → ‖v a‖ ≤ B) : ‖∑ a, c a z • v a‖ ≤ D * B := by
  grw [← hc, Finset.sum_mul]
  refine norm_sum_le_of_le _ fun a _ => ?_
  by_cases e : c a z = 0
  · simp [e]
  · grw [norm_smul, h a (sub a (subset_tsupport _ e))]

open Classical in
theorem exists_smooth (hK : IsCompact K) {i : α → Chart P} (hU : ∀ a, IsOpen (U a) ∧ U a ⊆ (i a).set) (cover : K ⊆ ⋃ a, U a) :
    ∃ (K' : Set ℂ) (D : ℝ), IsCompact K' ∧ Disjoint K' P ∧
    ∀ (G V : Type) [Monoid G] [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] [DistribMulAction G V] [SMulCommClass G ℂ V]
      (M : Cochain P G) (Λ ε : ℝ) (w : ℂ → ℝ) (f : α → ℂ → V), IsCocycle M → NormLE V M Λ → 0 ≤ Λ → 0 ≤ ε → (∀ z, 0 ≤ w z) →
      (∀ a, DifferentiableOn ℂ (f a) (U a) ∧ ∀ z ∈ U a, ‖f a z‖ ≤ w z) → (∀ a b, ∀ z ∈ U a ∩ U b, ‖f a z - M (i a) (i b) • f b z‖ ≤ ε) →
    ∃ g, IsSmooth M g ∧ AtMost g (Λ * w ·) ∧ AtMost (fun j => dbar (g j)) (K'.indicator fun z => D * Λ * if z ∈ K then ε else w z) ∧
      ∀ a, ∀ z ∈ U a ∩ K, ‖g (i a) z - f a z‖ ≤ ε := by
  obtain ⟨ψ, sm, cpt, sub, le, one⟩ := exists_cutoffs hK (hU · |>.1) cover
  choose D hD using fun a => (hasCompactSupport_dbar (cpt a)).exists_bound_of_continuous (contDiff_dbar (sm a)).continuous
  have hD (z) : ∑ a, ‖dbar (ψ a) z‖ ≤ ∑ a, D a := Finset.sum_le_sum fun a _ => hD a z
  have sub' (a) := tsupport_dbar.trans (sub a)
  have diff (a z) : DifferentiableAt ℝ (ψ a) z := (sm a).differentiable (by simp) z
  refine ⟨_, ∑ a, D a, isCompact_iUnion cpt, disjoint_iUnion_left.2 fun a => disjoint_left.2 fun z h => Chart.notMem ((hU a).2 (sub a h)),
    fun G V _ _ _ _ _ _ M Λ ε w f hM bound hΛ hε hw hf near => ?_⟩
  have term (j a z) : ContDiffAt ℝ ∞ (fun t => ψ a t • M j (i a) • f a t) z ∧
      dbar (fun t => ψ a t • M j (i a) • f a t) z = dbar (ψ a) z • M j (i a) • f a z := by
    by_cases h : z ∈ U a
    · have an : AnalyticAt ℂ (fun t => M j (i a) • f a t) z :=
        (((DistribSMul.toLinearMap ℂ V (M j (i a))).mkContinuous Λ (bound _ _)).analyticAt _).comp ((hf a).1.analyticAt ((hU a).1.mem_nhds h))
      refine ⟨(sm a).contDiffAt.smul (an.contDiffAt.restrict_scalars ℝ), ?_⟩
      rw [dbar_smul (diff a z) (an.differentiableAt.restrictScalars ℝ), dbar_eq_zero an.differentiableAt, smul_zero, zero_add]
    · have : ∀ᶠ t in 𝓝 z, ψ a t • M j (i a) • f a t = 0 :=
        (notMem_tsupport_iff_eventuallyEq.1 (mt (sub a ·) h)).mono fun t e => by simp [e]
      exact ⟨contDiffAt_const.congr_of_eventuallyEq this, by rw [dbar_of_eventually this, image_eq_zero_of_notMem_tsupport (mt (sub' a ·) h), zero_smul]⟩
  refine ⟨fun j z => ∑ a, ψ a z • M j (i a) • f a z, ⟨fun j k z hj hk => ?_, fun j z _ => (ContDiffAt.sum fun a _ => (term j a z).1).contDiffWithinAt⟩,
    fun j z _ => ?_, fun j z hj => ?_, fun b z ⟨hb, hz⟩ => ?_⟩
  · rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases e : ψ a z = 0
    · simp [e]
    · rw [smul_comm (M j k), ← mul_smul (M j k), hM.trans hj hk ((hU a).2 (sub a (subset_tsupport _ e)))]
  · exact (norm_sum_smul_le sub (le z) (mul_nonneg hΛ (hw z)) fun a h => by grw [bound _ _ _, (hf a).2 z h]).trans (one_mul _).le
  · beta_reduce
    simp only [dbar_sum fun a _ => (term j a z).1.differentiableAt (by simp), term, indicator, mul_assoc]
    split_ifs with h hz
    · obtain ⟨b, hb⟩ := mem_iUnion.1 (cover hz)
      have zero : ∑ a, dbar (ψ a) z = 0 := (dbar_sum fun a _ => diff a z).symm.trans (dbar_of_eventually (one z hz))
      simpa [smul_sub, ← Finset.sum_smul, zero] using
        norm_sum_smul_le (v := fun a => M j (i a) • f a z - M j (i b) • f b z) sub' (hD z) (mul_nonneg hΛ hε) fun a ha => by
          grw [← hM.trans hj ((hU a).2 ha) ((hU b).2 hb), mul_smul, ← smul_sub, bound _ _ _, near a b z ⟨ha, hb⟩]
    · exact norm_sum_smul_le sub' (hD z) (mul_nonneg hΛ (hw z)) fun a h => by grw [bound _ _ _, (hf a).2 z h]
    · simp [fun a => image_eq_zero_of_notMem_tsupport (f := dbar (ψ a)) fun m => h (mem_iUnion_of_mem a (tsupport_dbar m))]
  · simpa [smul_sub, ← Finset.sum_smul, (one z hz).self_of_nhds] using
      norm_sum_smul_le sub (le z) hε fun a ha => (norm_sub_rev ..).trans_le (near b a z ⟨hb, ha⟩)

end PCurvatureTheory.Near
