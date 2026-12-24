/- Reading edition
Establishes uniqueness for normalized trajectories and constructs segments through
finitely many points that meet a common constraint level transversely at both endpoints.
-/

import Mathlib
import P.AdditionalResults.P.PfaffianCountingProofFramework

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace PfaffianCounting.X

open Filter Topology Set MeasureTheory

variable {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → hasGraphSizeBound ι} {s g : hasGraphSizeBound ι}

omit [DecidableEq ι] in
theorem exists_lipschitz_bound (hWitness : ∀ j, Condition (v j)) (hs : Condition s) {K : Set (ι → ℝ)} (hK : IsCompact K) (h : ∀ x ∈ K, s x ≠ 0) :
    ∃ C, LipschitzOnWith C (fun x j => v j x / s x) K :=
  LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hK fun x hx => (contDiffAt_pi.2 fun j =>
    (hWitness j 1).contDiffAt.div (hs 1).contDiffAt (h x hx)).exists_lipschitzOnWith.imp fun _ =>
      .imp fun _ a => ⟨nhdsWithin_le_nhds a.1, a.2⟩

omit [DecidableEq ι] in
theorem exists_integral_curve_on_compact {w : (ι → ℝ) → ι → ℝ} {K : Set (ι → ℝ)} (hK : IsCompact K) {C : NNReal} (h : LipschitzOnWith C w K)
    {τ : ℝ} (hτ : 0 < τ) (p : ι → ℝ) : ∃ γ : ℝ → ι → ℝ, γ 0 = p ∧
      ∀ t ∈ Icc (-τ) τ, ContinuousAt γ t ∧ (γ t ∈ K → HasDerivAt γ (w (γ t)) t) := by
  obtain ⟨B, hBPos, hB⟩ := (hK.image_of_continuousOn h.continuousOn).isBounded.exists_pos_norm_le
  obtain ⟨u, h1, h2⟩ := h.extend_pi
  lift τ to NNReal using hτ.le
  lift B to NNReal using hBPos.le
  obtain ⟨γ, h3, h4⟩ := IsPicardLindelof.exists_eq_forall_mem_Icc_hasDerivWithinAt₀ (tmin := -(τ + 1)) (tmax := τ + 1)
    (f := fun _ x j => max (-B : ℝ) (min (B : ℝ) (u x j))) (t₀ := ⟨0, by constructor <;> linarith⟩) (x₀ := p)
    (a := B * (τ + 1)) (L := B) (K := 1 * C) ⟨fun _ _ => (LipschitzWith.of_dist_le_mul fun x y =>
      (dist_pi_le_iff (by positivity)).2 fun j => ((((LipschitzWith.eval j).comp h1).const_min _).const_max
        _).dist_le_mul x y).lipschitzOnWith, fun _ _ => continuousOn_const, fun _ _ x _ =>
      (pi_norm_le_iff_of_nonneg hBPos.le).2 fun j => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩,
      by simp⟩
  refine ⟨γ, h3, fun t ht => ?_⟩
  have a := (h4 t ⟨by linarith [ht.1], by linarith [ht.2]⟩).hasDerivAt
    (Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2]))
  refine ⟨a.continuousAt, fun b => a.congr_deriv (funext fun j => ?_)⟩
  have c := abs_le.1 ((norm_le_pi_norm _ j).trans (hB _ (mem_image_of_mem _ b)))
  rw [← h2 b, min_eq_right c.2, max_eq_right c.1]

theorem chain_of_normal (hg : Condition g) {γ : ℝ → ι → ℝ} {t : ℝ} (h : HasDerivAt γ (fun j => v j (γ t) / s (γ t)) t) :
    HasDerivAt (g ∘ γ) (coordWeight v g (γ t) / s (γ t)) t := by
  refine (((hg 1).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t h).congr_deriv ?_
  rw [pi_eq_sum_univ' fun j => v j (γ t) / s (γ t), map_sum, coordWeight, Finset.sum_apply, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, div_mul_eq_mul_div]; rfl

theorem smooth_directional_deriv (hWitness : ∀ j, Condition (v j)) (hg : Condition g) : Condition (coordWeight v g) := fun k => by
  rw [coordWeight, Finset.sum_fn]
  exact ContDiff.sum fun j _ => (hWitness j k).mul (((hg (k + 1)).fderiv_right (by simp)).clm_apply contDiff_const)

theorem first {κ : Type} [Fintype κ] {u : κ → ℝ → ℝ} {η τ : ℝ} (hu : ∀ k, ∀ t ∈ Icc 0 τ, ContinuousAt (u k) t)
    (h0 : ∀ k, η < u k 0) (h1 : ¬ ∀ t ∈ Icc 0 τ, ∀ k, η < u k t) :
    ∃ b ∈ Ioc 0 τ, (∀ t ∈ Ico 0 b, ∀ k, η < u k t) ∧ (∀ t ∈ Icc 0 b, ∀ k, η ≤ u k t) ∧ ∃ k, u k b = η := by
  push Not at h1
  obtain ⟨b, h2, h3⟩ := (isCompact_iUnion fun k => isCompact_Icc.of_isClosed_subset
    ((continuousOn_of_forall_continuousAt (hu k)).preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := η)))
      inter_subset_left).exists_isLeast (h1.imp fun t a => mem_iUnion.2 (a.2.imp fun k c => ⟨a.1, c⟩))
  obtain ⟨k, h4, h5⟩ := mem_iUnion.1 h2
  have hbPos : 0 < b := h4.1.lt_of_ne (by rintro rfl; exact (h0 k).not_ge h5)
  have hBelow2 : ∀ t ∈ Ico 0 b, ∀ k, η < u k t := fun t a k => not_le.1 fun c => a.2.not_ge
    (h3 (mem_iUnion.2 ⟨k, ⟨a.1, a.2.le.trans h4.2⟩, c⟩))
  have h7 : ∀ k, η ≤ u k b := fun k => ge_of_tendsto ((hu k b h4).tendsto.mono_left (nhdsWithin_le_nhds (s := Iio b)))
    (mem_of_superset (Ico_mem_nhdsLT hbPos) fun t a => (hBelow2 t a k).le)
  exact ⟨b, ⟨hbPos, h4.2⟩, hBelow2, fun t a k => a.2.eq_or_lt.elim (fun e => e ▸ h7 k) fun c => (hBelow2 t ⟨a.1, c⟩ k).le,
    k, le_antisymm h5 (h7 k)⟩

theorem normalized_flow_exit : SegmentOutputBound := by
  refine fun ι _ _ v hWitness => ⟨fun s γ γ' a b hs h h' e hUpper38 => ?_, fun κ _ h f P hh hf hO hs hP => ?_⟩
  · have c : ∀ γ, IsIntegralCurve v s γ a b → ContinuousOn γ (Icc a b) := fun γ h t ht => (h t ht).2.continuousAt.continuousWithinAt
    obtain ⟨C, hC⟩ := exists_lipschitz_bound hWitness hs ((isCompact_Icc.image_of_continuousOn (c γ h)).union
      (isCompact_Icc.image_of_continuousOn (c γ' h'))) (by
        rintro _ (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩); exacts [(h t ht).1, (h' t ht).1])
    exact ODE_solution_unique_of_mem_Icc_left (fun _ _ => hC) (c γ h)
      (fun t ht => (h t (Ioc_subset_Icc_self ht)).2.hasDerivWithinAt)
      (fun t ht => Or.inl ⟨t, Ioc_subset_Icc_self ht, rfl⟩) (c γ' h')
      (fun t ht => (h' t (Ioc_subset_Icc_self ht)).2.hasDerivWithinAt)
      (fun t ht => Or.inr ⟨t, Ioc_subset_Icc_self ht, rfl⟩) e ⟨le_rfl, hUpper38⟩
  obtain ⟨ε, e1, ε0⟩ := ((((eventually_all_finset P).2 fun p hp => eventually_all.2 fun k => gt_mem_nhds
    (hP p hp k)).filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have sub : {x | ∀ k, ε / 2 ≤ h k x} ⊆ {x | ∀ k, 0 < h k x} := fun x a k => (half_pos ε0).trans_le (a k)
  have hK := Metric.isCompact_of_isClosed_isBounded (setOf_forall _ ▸ isClosed_iInter fun k =>
    isClosed_le continuous_const (hh k 0).continuous) (hO.subset sub)
  obtain ⟨C, hC⟩ := exists_lipschitz_bound hWitness (smooth_directional_deriv hWitness hf) hK fun x a => hs x (sub a)
  obtain ⟨B, hBPos, hB⟩ := (hK.image (hf 0).continuous).isBounded.exists_pos_norm_le
  choose γ hStepAux5 g1 using exists_integral_curve_on_compact hK hC (mul_pos three_pos hBPos)
  obtain ⟨η, h1, h2, h3⟩ := (Measure.dense_of_ae ((eventually_all_finset P).2 fun p _ => eventually_all.2 fun k =>
    measure_eq_zero_iff_ae_notMem.1 (addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (s := {t | HasDerivAt (h k ∘ γ p) 0 t}) (fun t a => a.hasFDerivAt.hasFDerivWithinAt)
        fun _ _ => by simp))).exists_between (half_lt_self ε0)
  refine ⟨η, (half_pos ε0).trans h2, fun p hp => ?_⟩
  have tr : ∀ a b, -(3 * B) ≤ a → b ≤ 3 * B → (∀ t ∈ Icc a b, ∀ k, η ≤ h k (γ p t)) → IsIntegralCurve v (coordWeight v f) (γ p) a b :=
    fun a b ha hb c t ht => ⟨hs _ (sub fun k => h2.le.trans (c t ht k)), (g1 p t (Icc_subset_Icc ha hb ht)).2
      fun k => h2.le.trans (c t ht k)⟩
  have ex : ∀ a b, -(3 * B) ≤ a → b ≤ 3 * B → b - a = 3 * B → ¬ ∀ t ∈ Icc a b, ∀ k, η < h k (γ p t) :=
    fun a b ha hb hUpper38 c => by
      have d := fun t ht => (chain_of_normal hf (tr a b ha hb (fun t ht k => (c t ht k).le) t ht).2).congr_deriv
        (div_self (tr a b ha hb (fun t ht k => (c t ht k).le) t ht).1)
      obtain ⟨-, -, e⟩ := exists_hasDerivAt_eq_slope _ _ (by linarith : a < b)
        (fun t ht => (d t ht).continuousAt.continuousWithinAt) fun t ht => d t (Ioo_subset_Icc_self ht)
      have n := fun t ht => abs_le.1 (hB _ (mem_image_of_mem f fun k => h2.le.trans (c t ht k).le))
      rw [hUpper38, eq_div_iff (by positivity), Function.comp_apply, Function.comp_apply] at e
      linarith [(n a ⟨le_rfl, by linarith⟩).1, (n b ⟨by linarith, le_rfl⟩).2]
  have c := fun k t ht => (hh k 0).continuous.continuousAt.comp (g1 p t ht).1
  have z : ∀ k, η < h k (γ p 0) := fun k => (hStepAux5 p).symm ▸ h3.trans (e1 p hp k)
  obtain ⟨b, hbPos2, hbLe, hBelow, hAtB⟩ := first (u := fun k t => h k (γ p t)) (fun k t ht => c k t ⟨by linarith [ht.1], ht.2⟩) z
    (ex 0 _ (by linarith) le_rfl (sub_zero _))
  obtain ⟨a, a1, a2, a3, haProp⟩ := first (u := fun k t => h k (γ p (-t))) (τ := 3 * B) (fun k t ht =>
    (c k (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩).comp continuous_neg.continuousAt) (by simpa using z)
    fun d => ex _ 0 le_rfl (by linarith) (by ring) fun t ht => by
      simpa using d (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have T := tr (-a) b (neg_le_neg a1.2) hbPos2.2 fun t ht => (le_total 0 t).elim (fun d => hBelow t ⟨d, ht.2⟩) fun d => by
    simpa using a3 (-t) ⟨by linarith, by linarith [ht.1]⟩
  refine ⟨γ p, -a, b, neg_lt_zero.2 a1.1, hbPos2.1, hStepAux5 p, T, fun t ht => (le_total 0 t).elim (fun d => hbLe t ⟨d, ht.2⟩)
    fun d => by simpa using a2 (-t) ⟨by linarith, by linarith [ht.1]⟩, fun t ht => Exists.imp (fun k d => ⟨d, fun e =>
      h1 p hp k ⟨t, (chain_of_normal (hh k) (T t ?_).2).congr_deriv (by rw [e, zero_div]), d⟩⟩) ?_⟩
  all_goals rcases ht with rfl | rfl
  exacts [⟨le_rfl, by linarith [a1.1, hbPos2.1]⟩, ⟨by linarith [a1.1, hbPos2.1], le_rfl⟩, haProp, hAtB]

end PfaffianCounting.X
