-- SPDX-License-Identifier: Apache-2.0
-- Contributed directly in this pull request; there is no other public copy.
-- Helper declarations are in the namespace Prove2MeConvexTilingSideAverages.Proof_lower_mean.
/-
Copyright 2026 Jaaaayden.
Released under the Apache License, Version 2.0; see LICENSE.

Proof written by Claude Opus 5.6 in an automated proving harness; see README.md.
Uses the mission definitions from solved-conjectures (MIT).
-/
import Mathlib
import Definitions.Def_Prove2MeConvexTilingSideAverages

open Prove2MeConvexTilingSideAverages

open scoped BigOperators

namespace Prove2MeConvexTilingSideAverages.Proof_lower_mean

open MeasureTheory Metric in
lemma ct_pack {lam mu : ℝ} (T : Tiling lam mu) (F : Finset ℕ) (ρ s : ℝ) (hρ : 0 < ρ) (hs : 0 ≤ s)
    (h : ∀ i ∈ F, ∃ a : Plane, closedBall a ρ ⊆ T.tiles i ∧ closedBall a ρ ⊆ closedBall 0 s) :
    (F.card : ℝ) * ρ ^ 2 ≤ s ^ 2 := by
  classical
  choose! a ha hb using h
  have hd : (F : Set ℕ).PairwiseDisjoint (fun i => ball (a i) ρ) := by
    intro i hi j hj hij
    have h1 : ball (a i) ρ ⊆ interior (T.tiles i) :=
      interior_maximal (ball_subset_closedBall.trans (ha i hi)) isOpen_ball
    have h2 : ball (a j) ρ ⊆ interior (T.tiles j) :=
      interior_maximal (ball_subset_closedBall.trans (ha j hj)) isOpen_ball
    exact (T.disjointInteriors i j hij).mono h1 h2
  have h3 := measure_biUnion_finset (μ := (volume : Measure Plane)) hd (fun i _ => measurableSet_ball)
  have h4 : volume (⋃ i ∈ F, ball (a i) ρ) ≤ volume (closedBall (0 : Plane) s) := by
    apply measure_mono
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨i, hi, hx⟩ := hx
    exact hb i hi (ball_subset_closedBall hx)
  rw [h3] at h4
  have e1 : ∀ i, volume (ball (a i) ρ) = ENNReal.ofReal (ρ ^ 2) * volume (ball (0 : Plane) 1) := by
    intro i
    have := Measure.addHaar_ball (volume : Measure Plane) (a i) hρ.le
    simpa using this
  have e2 : volume (closedBall (0 : Plane) s) = ENNReal.ofReal (s ^ 2) * volume (ball (0 : Plane) 1) := by
    have := Measure.addHaar_closedBall (volume : Measure Plane) 0 hs
    simpa using this
  simp only [e1, Finset.sum_const, nsmul_eq_mul] at h4
  rw [e2, ← mul_assoc] at h4
  have hA0 : volume (ball (0 : Plane) 1) ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hA1 : volume (ball (0 : Plane) 1) ≠ ⊤ := measure_ball_lt_top.ne
  rw [ENNReal.mul_le_mul_iff_left hA0 hA1] at h4
  have h5 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h4
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_natCast] at h5

open Metric in
lemma ct_shrink {mu : ℝ} (C : Set Plane) (hC : Convex ℝ C) (a b x : Plane) (r ρ t : ℝ) (hρ : 0 < ρ) (hr : ρ ≤ r)
    (h1 : closedBall a r ⊆ C) (h2 : C ⊆ closedBall b (mu * r)) (hx : x ∈ C) (hxt : ‖x‖ ≤ t) :
    ∃ a' : Plane, closedBall a' ρ ⊆ C ∧ closedBall a' ρ ⊆ closedBall 0 (t + 2 * mu * ρ) := by
  have hr0 : 0 < r := hρ.trans_le hr
  have key : ∀ y ∈ closedBall (x + (ρ / r) • (a - x)) ρ, ∃ z ∈ C, y = x + (ρ / r) • (z - x) := by
    intro y hy
    refine ⟨x + (r / ρ) • (y - x), h1 ?_, ?_⟩
    · rw [mem_closedBall, dist_eq_norm] at hy ⊢
      have : x + (r / ρ) • (y - x) - a = (r / ρ) • (y - (x + (ρ / r) • (a - x))) := by
        have : (r / ρ) * (ρ / r) = 1 := by field_simp
        rw [← sub_sub, smul_sub (r/ρ) (y - x), smul_smul, this]
        module
      rw [this, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc r / ρ * _ ≤ r / ρ * ρ := by gcongr
        _ = r := by field_simp
    · have : (ρ / r) * (r / ρ) = 1 := by field_simp
      rw [add_sub_cancel_left, smul_smul, this]; module
  refine ⟨x + (ρ / r) • (a - x), ?_, ?_⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := key y hy
    exact hC.add_smul_sub_mem hx hz ⟨by positivity, by rw [div_le_one hr0]; exact hr⟩
  · intro y hy
    obtain ⟨z, hz, rfl⟩ := key y hy
    have hz' := h2 hz
    have hx' := h2 hx
    rw [mem_closedBall] at hz' hx'
    have hzx : ‖z - x‖ ≤ 2 * mu * r := by
      rw [← dist_eq_norm]
      linarith [dist_triangle_right z x b]
    rw [mem_closedBall_zero_iff]
    calc _ ≤ ‖x‖ + ‖(ρ / r) • (z - x)‖ := norm_add_le _ _
      _ ≤ t + (ρ / r) * (2 * mu * r) := by
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]; gcongr
      _ = _ := by field_simp

noncomputable def ctJ : Plane ≃ₗᵢ[ℝ] Plane where
  toFun v := !₂[-v 1, v 0]
  invFun v := !₂[v 1, -v 0]
  map_add' v w := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by simp [EuclideanSpace.norm_eq, Fin.sum_univ_two, add_comm]

lemma ctJ_inner (v y : Plane) : inner ℝ (ctJ v) y = v 0 * y 1 - v 1 * y 0 := by
  simp [ctJ, PiLp.inner_apply, Fin.sum_univ_two]; ring

lemma ctJ_par (v y : Plane) (hv : v ≠ 0) (h : inner ℝ (ctJ v) y = 0) : ∃ s : ℝ, y = s • v := by
  rw [ctJ_inner] at h
  by_cases h0 : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro h1; apply hv; ext i; fin_cases i <;> simp [h0, h1]
    refine ⟨y 1 / v 1, ?_⟩
    have : y 0 = 0 := by simpa [h0, h1] using h
    ext i; fin_cases i
    · simp [h0, this]
    · simp; field_simp
  · refine ⟨y 0 / v 0, ?_⟩
    ext i; fin_cases i
    · simp; field_simp
    · simp; field_simp; linarith

def ctNor (C : Set Plane) (p : Plane) : Set Plane := {u | ∀ x ∈ C, inner ℝ u (x - p) ≤ 0} ∩ Metric.ball 0 1
def ctOp (C : Set Plane) (p : Plane) : Set Plane := {v | ∃ t : ℝ, 0 < t ∧ p + t • v ∈ interior C} ∩ Metric.ball 0 1

lemma ctNor_meas (C : Set Plane) (p : Plane) : MeasurableSet (ctNor C p) := by
  refine IsClosed.measurableSet ?_ |>.inter measurableSet_ball
  have : {u : Plane | ∀ x ∈ C, inner ℝ u (x - p) ≤ 0} = ⋂ x ∈ C, {u : Plane | inner ℝ u (x - p) ≤ 0} := by
    ext; simp
  rw [this]
  exact isClosed_biInter fun x _ => isClosed_le (by fun_prop) (by fun_prop)

lemma ctOp_meas (C : Set Plane) (p : Plane) : MeasurableSet (ctOp C p) := by
  refine IsOpen.measurableSet ?_ |>.inter measurableSet_ball
  have : {v : Plane | ∃ t : ℝ, 0 < t ∧ p + t • v ∈ interior C} = ⋃ t : ℝ, ⋃ _ : 0 < t, {v : Plane | p + t • v ∈ interior C} := by
    ext; simp
  rw [this]
  exact isOpen_iUnion fun t => isOpen_iUnion fun _ => isOpen_interior.preimage (by fun_prop)

open MeasureTheory Metric in
lemma ct_half (C : Set Plane) (p : Plane) (hC : Convex ℝ C) (hne : (interior C).Nonempty) :
    volume (ball (0 : Plane) 1) ≤ 2 * volume (ctNor C p) + 2 * volume (ctOp C p) := by
  have hsub : ball (0 : Plane) 1 ⊆ (ctOp C p ∪ Neg.neg ⁻¹' ctOp C p) ∪
      (ctJ ⁻¹' ctNor C p ∪ ctJ ⁻¹' (Neg.neg ⁻¹' ctNor C p)) := by
    intro v hv
    have hv' : -v ∈ ball (0 : Plane) 1 := by simpa using hv
    have hJ : ctJ v ∈ ball (0 : Plane) 1 := by simpa using hv
    have hJ' : -ctJ v ∈ ball (0 : Plane) 1 := by simpa using hv
    by_cases hz : v = 0
    · right; left; subst hz; exact ⟨by simp, hJ⟩
    by_cases hex : ∃ x ∈ interior C, inner ℝ (ctJ v) (x - p) = 0
    · left
      obtain ⟨x, hx, h0⟩ := hex
      obtain ⟨s, hs⟩ := ctJ_par v _ hz h0
      have hxs : x = p + s • v := by rw [← hs]; abel
      rcases lt_trichotomy s 0 with h | h | h
      · right; exact ⟨⟨-s, by linarith, by simpa [← hxs] using hx⟩, hv'⟩
      · left
        refine ⟨?_, hv⟩
        have hpi : p ∈ interior C := by simpa [hxs, h] using hx
        have hc : Filter.Tendsto (fun t : ℝ => p + t • v) (nhdsWithin 0 (Set.Ioi 0)) (nhds p) := by
          have : Continuous (fun t : ℝ => p + t • v) := by fun_prop
          have := this.tendsto 0
          simp only [zero_smul, add_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        have h1 := hc.eventually (isOpen_interior.mem_nhds hpi)
        obtain ⟨t, h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
        exact ⟨t, h3, h2⟩
      · left; exact ⟨⟨s, h, hxs ▸ hx⟩, hv⟩
    · right
      push Not at hex
      have hcont : ContinuousOn (fun x : Plane => inner ℝ (ctJ v) (x - p)) (interior C) := by fun_prop
      have hpre := hC.interior.isPreconnected
      have hcc : C ⊆ closure (interior C) := by
        rw [hC.closure_interior_eq_closure_of_nonempty_interior hne]; exact subset_closure
      have hdich : (∀ x ∈ interior C, inner ℝ (ctJ v) (x - p) ≤ 0) ∨ (∀ x ∈ interior C, 0 ≤ inner ℝ (ctJ v) (x - p)) := by
        by_contra hcon
        push Not at hcon
        obtain ⟨⟨x, hx, hx1⟩, ⟨y, hy, hy1⟩⟩ := hcon
        obtain ⟨z, hz, hz0⟩ := hpre.intermediate_value hy hx hcont ⟨hy1.le, hx1.le⟩
        exact hex z hz hz0
      rcases hdich with h | h
      · left
        refine ⟨fun x hx => ?_, hJ⟩
        have : closure (interior C) ⊆ {x : Plane | inner ℝ (ctJ v) (x - p) ≤ 0} :=
          closure_minimal h (isClosed_le (by fun_prop) (by fun_prop))
        exact this (hcc hx)
      · right
        refine ⟨fun x hx => ?_, hJ'⟩
        have h2 : closure (interior C) ⊆ {x : Plane | 0 ≤ inner ℝ (ctJ v) (x - p)} :=
          closure_minimal h (isClosed_le (by fun_prop) (by fun_prop))
        have h3 : 0 ≤ inner ℝ (ctJ v) (x - p) := h2 (hcc hx)
        rw [inner_neg_left]; linarith
  have m1 : volume (Neg.neg ⁻¹' ctOp C p) = volume (ctOp C p) := Measure.measure_preimage_neg _ _
  have m2 : volume (ctJ ⁻¹' ctNor C p) = volume (ctNor C p) :=
    ctJ.measurePreserving.measure_preimage (ctNor_meas C p).nullMeasurableSet
  have m3 : volume (ctJ ⁻¹' (Neg.neg ⁻¹' ctNor C p)) = volume (ctNor C p) := by
    rw [ctJ.measurePreserving.measure_preimage (measurable_neg (ctNor_meas C p)).nullMeasurableSet]
    exact Measure.measure_preimage_neg _ _
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := (measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_union_le _ _))
    _ = _ := by rw [m1, m2, m3]; ring

lemma ct_int {lam mu : ℝ} (hlam : 0 < lam) (T : Tiling lam mu) (i : ℕ) : (interior (T.tiles i)).Nonempty := by
  obtain ⟨a, b, r, hr, h1, h2⟩ := T.boundedEccentricity i
  exact ⟨a, interior_maximal (Metric.ball_subset_closedBall.trans h1) Metric.isOpen_ball
    (Metric.mem_ball_self (hlam.trans_le hr))⟩

lemma ct_opdisj {lam mu : ℝ} (T : Tiling lam mu) (i j : ℕ) (hij : i ≠ j) (p : Plane)
    (hi : p ∈ T.tiles i) (hj : p ∈ T.tiles j) : Disjoint (ctOp (T.tiles i) p) (ctOp (T.tiles j) p) := by
  rw [Set.disjoint_left]
  rintro v ⟨⟨t, ht, h1⟩, -⟩ ⟨⟨s, hs, h2⟩, -⟩
  have aux : ∀ C : Set Plane, Convex ℝ C → p ∈ C → ∀ t : ℝ, 0 < t → p + t • v ∈ interior C → ∀ m : ℝ, 0 < m → m ≤ t →
      p + m • v ∈ interior C := by
    intro C hC hp t ht h m hm hmt
    have := hC.add_smul_sub_mem_interior hp h (t := m / t) ⟨by positivity, by rw [div_le_one ht]; exact hmt⟩
    rwa [add_sub_cancel_left, smul_smul, div_mul_cancel₀ _ ht.ne'] at this
  have hm : 0 < min t s := lt_min ht hs
  exact Set.disjoint_left.1 (T.disjointInteriors i j hij)
    (aux _ (T.convex i) hi t ht h1 _ hm (min_le_left _ _)) (aux _ (T.convex j) hj s hs h2 _ hm (min_le_right _ _))

open MeasureTheory Metric in
lemma ct_ptsum {lam mu : ℝ} (hlam : 0 < lam) (T : Tiling lam mu) (p : Plane) (G : Finset ℕ)
    (hG : ∀ i ∈ G, p ∈ T.tiles i) :
    (G.card : ENNReal) * volume (ball (0 : Plane) 1) ≤
      2 * ∑ i ∈ G, volume (ctNor (T.tiles i) p) + 2 * volume (ball (0 : Plane) 1) := by
  have h1 : ∑ i ∈ G, volume (ctOp (T.tiles i) p) ≤ volume (ball (0 : Plane) 1) := by
    rw [← measure_biUnion_finset (fun i hi j hj hij => ct_opdisj T i j hij p (hG i hi) (hG j hj)) (fun i _ => ctOp_meas _ _)]
    apply measure_mono
    exact Set.iUnion₂_subset fun i _ => Set.inter_subset_right
  calc _ = ∑ i ∈ G, volume (ball (0 : Plane) 1) := by simp
    _ ≤ ∑ i ∈ G, (2 * volume (ctNor (T.tiles i) p) + 2 * volume (ctOp (T.tiles i) p)) :=
      Finset.sum_le_sum fun i _ => ct_half _ _ (T.convex i) (ct_int hlam T i)
    _ = 2 * ∑ i ∈ G, volume (ctNor (T.tiles i) p) + 2 * ∑ i ∈ G, volume (ctOp (T.tiles i) p) := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ ≤ _ := by gcongr

open MeasureTheory Metric in
lemma ct_nsum (C : Set Plane) (F : Finset Plane) (hF : ∀ p ∈ F, p ∈ C) :
    ∑ p ∈ F, volume (ctNor C p) ≤ volume (ball (0 : Plane) 1) := by
  rw [← measure_biUnion_finset₀ (μ := volume) (s := F) (f := fun p => ctNor C p) ?_ (fun p _ => (ctNor_meas C p).nullMeasurableSet)]
  · apply measure_mono
    exact Set.iUnion₂_subset fun i _ => Set.inter_subset_right
  · intro p hp q hq hpq
    have hsub : ctNor C p ∩ ctNor C q ⊆ (LinearMap.ker (innerₛₗ ℝ (q - p)) : Submodule ℝ Plane) := by
      rintro u ⟨⟨h1, -⟩, ⟨h2, -⟩⟩
      have h1 := h1 q (hF q hq)
      have h2 := h2 p (hF p hp)
      simp only [SetLike.mem_coe, LinearMap.mem_ker, innerₛₗ_apply_apply]
      rw [real_inner_comm]
      have : inner ℝ u (p - q) = - inner ℝ u (q - p) := by rw [← inner_neg_right]; simp
      linarith
    refine measure_mono_null hsub (Measure.addHaar_submodule _ _ ?_)
    intro htop
    have : q - p ∈ LinearMap.ker (innerₛₗ ℝ (q - p)) := by rw [htop]; trivial
    simp only [LinearMap.mem_ker, innerₛₗ_apply_apply, inner_self_eq_zero] at this
    exact hpq (sub_eq_zero.1 this).symm

open Metric in
lemma ct_locfin {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (T : Tiling lam mu) (t : ℝ) :
    {i : ℕ | (T.tiles i ∩ closedBall 0 t).Nonempty}.Finite := by
  by_contra hinf
  have hinf : {i : ℕ | (T.tiles i ∩ closedBall 0 t).Nonempty}.Infinite := hinf
  have ht : 0 ≤ t := by
    obtain ⟨i, x, -, hx⟩ := hinf.nonempty
    exact (norm_nonneg x).trans (by simpa using hx)
  obtain ⟨k, hk⟩ := exists_nat_gt ((t + 2 * mu * lam) ^ 2 / lam ^ 2)
  obtain ⟨F, hF, hc⟩ := hinf.exists_subset_card_eq k
  have := ct_pack T F lam (t + 2 * mu * lam) hlam (by positivity) (by
    intro i hi
    obtain ⟨x, hx, hxt⟩ := hF hi
    obtain ⟨a, b, r, hr, h1, h2⟩ := T.boundedEccentricity i
    exact ct_shrink _ (T.convex i) a b x r lam t hlam hr h1 h2 hx (by simpa using hxt))
  rw [hc] at this
  rw [div_lt_iff₀ (by positivity)] at hk
  linarith

open Metric in
lemma ct_three {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (T : Tiling lam mu) (i : ℕ) (p : Plane)
    (hp : p ∈ (T.tiles i).extremePoints ℝ) (G : Finset ℕ) (hG : ∀ j, p ∈ T.tiles j → j ∈ G) : 3 ≤ G.card := by
  classical
  by_contra hcard
  have hpi : p ∈ T.tiles i := hp.1
  have h1 : (G.erase i).card ≤ 1 := by
    rw [Finset.card_erase_of_mem (hG i hpi)]; omega
  obtain ⟨j, hj⟩ := Finset.card_le_one_iff_subset_singleton.1 h1
  have hij : ∀ k, p ∈ T.tiles k → k = i ∨ k = j := by
    intro k hk
    by_cases h : k = i
    · exact Or.inl h
    · right; simpa using hj (Finset.mem_erase.2 ⟨h, hG k hk⟩)
  have hnb : ∃ ε > 0, ball p ε ⊆ T.tiles i ∪ T.tiles j := by
    set W := {k : ℕ | (T.tiles k ∩ closedBall 0 (‖p‖ + 1)).Nonempty} \ {k | p ∈ T.tiles k} with hW
    have hWf : W.Finite := (ct_locfin hlam hmu T _).subset Set.diff_subset
    have hZ : IsClosed (⋃ k ∈ W, T.tiles k) := hWf.isClosed_biUnion fun k _ => (T.compact k).isClosed
    have hpZ : p ∈ (⋃ k ∈ W, T.tiles k)ᶜ ∩ ball p 1 := by
      refine ⟨?_, mem_ball_self one_pos⟩
      simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      intro k hk hpk
      exact hk.2 hpk
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 (hZ.isOpen_compl.inter isOpen_ball) p hpZ
    refine ⟨ε, hε, fun y hy => ?_⟩
    obtain ⟨hy1, hy2⟩ := hb hy
    obtain ⟨k, hk⟩ := T.cover y
    have hyn : ‖y‖ ≤ ‖p‖ + 1 := by
      rw [mem_ball, dist_eq_norm] at hy2
      have := norm_le_insert' y p
      linarith
    have hpk : p ∈ T.tiles k := by
      by_contra hpk
      apply hy1
      simp only [Set.mem_iUnion]
      exact ⟨k, ⟨⟨y, hk, by simpa using hyn⟩, hpk⟩, hk⟩
    rcases hij k hpk with rfl | rfl
    · exact Or.inl hk
    · exact Or.inr hk
  obtain ⟨ε, hε, hb⟩ := hnb
  have hcc : ∀ k, T.tiles k ⊆ closure (interior (T.tiles k)) := by
    intro k
    rw [(T.convex k).closure_interior_eq_closure_of_nonempty_interior (ct_int hlam T k)]; exact subset_closure
  have hu : ∃ u : Plane, u ≠ 0 ∧ ∀ y ∈ ball p ε, inner ℝ u (y - p) < 0 → y ∈ T.tiles i := by
    by_cases hpj : i ≠ j ∧ p ∈ T.tiles j
    · obtain ⟨hne, hpj⟩ := hpj
      obtain ⟨f, c, hf1, hf2⟩ := geometric_hahn_banach_open_open (T.convex i).interior isOpen_interior
        (T.convex j).interior isOpen_interior (T.disjointInteriors i j hne)
      have g1 : ∀ y ∈ T.tiles i, f y ≤ c := by
        intro y hy
        have : closure (interior (T.tiles i)) ⊆ {y | f y ≤ c} :=
          closure_minimal (fun y hy => (hf1 y hy).le) (isClosed_le (by fun_prop) (by fun_prop))
        exact this (hcc i hy)
      have g2 : ∀ y ∈ T.tiles j, c ≤ f y := by
        intro y hy
        have : closure (interior (T.tiles j)) ⊆ {y | c ≤ f y} :=
          closure_minimal (fun y hy => (hf2 y hy).le) (isClosed_le (by fun_prop) (by fun_prop))
        exact this (hcc j hy)
      have hiu : ∀ y, inner ℝ ((InnerProductSpace.toDual ℝ Plane).symm f) y = f y := fun y =>
        InnerProductSpace.toDual_symm_apply
      refine ⟨(InnerProductSpace.toDual ℝ Plane).symm f, ?_, ?_⟩
      · intro h0
        obtain ⟨y, hy⟩ := ct_int hlam T i
        obtain ⟨z, hz⟩ := ct_int hlam T j
        have e1 := hf1 y hy
        have e2 := hf2 z hz
        rw [← hiu, h0, inner_zero_left] at e1 e2
        linarith
      · intro y hy hlt
        rw [hiu, map_sub] at hlt
        rcases hb hy with h | h
        · exact h
        · have := g1 p hpi
          have := g2 y h
          linarith
    · refine ⟨EuclideanSpace.single 0 1, by simp, fun y hy _ => ?_⟩
      have hb' : ∃ ε' > 0, ball p ε' ⊆ T.tiles i := by
        by_cases h : i = j
        · subst h; exact ⟨ε, hε, by simpa using hb⟩
        · have hpj' : p ∉ T.tiles j := fun h' => hpj ⟨h, h'⟩
          obtain ⟨ε', hε', hb''⟩ := Metric.isOpen_iff.1 ((T.compact j).isClosed.isOpen_compl.inter isOpen_ball) p
            ⟨hpj', mem_ball_self hε⟩
          exact ⟨ε', hε', fun z hz => (hb (hb'' hz).2).resolve_right (hb'' hz).1⟩
      exfalso
      obtain ⟨ε', hε', hb'⟩ := hb'
      set w : Plane := EuclideanSpace.single 0 (ε' / 2) with hw
      have hwn : ‖w‖ = ε' / 2 := by simp [hw, abs_of_pos hε']
      have := (mem_extremePoints.1 hp).2 (p + w) (hb' (by simp [hwn]; linarith)) (p - w) (hb' (by simp [mem_ball, dist_eq_norm, hwn]; linarith))
        ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by module⟩
      have h0 : w = 0 := by simpa using this.1
      rw [h0, norm_zero] at hwn
      linarith
  obtain ⟨u, hu0, hu⟩ := hu
  have aux : ∀ w : Plane, inner ℝ u w = 0 → ‖w‖ < ε → p + w ∈ T.tiles i := by
    intro w hw hwn
    have hc : Filter.Tendsto (fun t : ℝ => p + w - t • u) (nhdsWithin 0 (Set.Ioi 0)) (nhds (p + w)) := by
      have : Continuous (fun t : ℝ => p + w - t • u) := by fun_prop
      have := this.tendsto 0
      simp only [zero_smul, sub_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    refine (T.compact i).isClosed.mem_of_tendsto hc ?_
    have h2 := hc.eventually (isOpen_ball.mem_nhds (show p + w ∈ ball p ε by simpa using hwn))
    filter_upwards [h2, self_mem_nhdsWithin] with t ht ht0
    apply hu _ ht
    have : p + w - t • u - p = w - t • u := by abel
    rw [this, inner_sub_right, hw, inner_smul_right, real_inner_self_eq_norm_sq]
    have : 0 < ‖u‖ := norm_pos_iff.2 hu0
    have ht0 : 0 < t := ht0
    have : 0 < t * ‖u‖ ^ 2 := by positivity
    linarith
  have hun : 0 < ‖u‖ := norm_pos_iff.2 hu0
  have hJ0 : inner ℝ u (ctJ u) = 0 := by rw [real_inner_comm, ctJ_inner]; ring
  set w : Plane := (ε / (2 * ‖u‖)) • ctJ u with hw
  have hwn : ‖w‖ = ε / 2 := by
    rw [hw, norm_smul, Real.norm_of_nonneg (by positivity), LinearIsometryEquiv.norm_map]; field_simp
  have hwi : inner ℝ u w = 0 := by rw [hw, inner_smul_right, hJ0, mul_zero]
  have m1 := aux w hwi (by rw [hwn]; linarith)
  have m2 := aux (-w) (by rw [inner_neg_right, hwi, neg_zero]) (by rw [norm_neg, hwn]; linarith)
  have := (mem_extremePoints.1 hp).2 _ m1 _ m2 ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, by module⟩
  have h0 : w = 0 := by simpa using this.1
  rw [h0, norm_zero] at hwn
  linarith

open MeasureTheory Metric in
lemma ct_count {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (T : Tiling lam mu) (S U : Finset ℕ)
    (E : ℕ → Finset Plane) (hE : ∀ i ∈ S, ∀ p ∈ E i, p ∈ (T.tiles i).extremePoints ℝ)
    (hU : ∀ i ∈ S, ∀ p ∈ T.tiles i, ∀ j, p ∈ T.tiles j → j ∈ U) :
    ∑ i ∈ S, (E i).card ≤ 6 * U.card := by
  classical
  set A := volume (ball (0 : Plane) 1) with hA
  have hA0 : A ≠ 0 := (measure_ball_pos _ _ one_pos).ne'
  have hA1 : A ≠ ⊤ := measure_ball_lt_top.ne
  set V := S.biUnion E with hV
  have hVm : ∀ p ∈ V, ∃ i ∈ S, p ∈ (T.tiles i).extremePoints ℝ := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.1 hp
    exact ⟨i, hi, hE i hi p hpi⟩
  have h1 : ∑ i ∈ S, (E i).card ≤ ∑ p ∈ V, (U.filter (fun j => p ∈ T.tiles j)).card := by
    have e := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := S) (t := V) (fun i p => p ∈ E i)
    have e2 : ∑ i ∈ S, (E i).card = ∑ i ∈ S, (V.bipartiteAbove (fun i p => p ∈ E i) i).card := by
      refine Finset.sum_congr rfl fun i hi => ?_
      congr 1
      ext p
      simp only [Finset.mem_bipartiteAbove]
      exact ⟨fun h => ⟨Finset.mem_biUnion.2 ⟨i, hi, h⟩, h⟩, fun h => h.2⟩
    rw [e2, e]
    refine Finset.sum_le_sum fun p hp => Finset.card_le_card ?_
    intro i hi
    simp only [Finset.mem_bipartiteBelow] at hi
    have := (hE i hi.1 p hi.2).1
    exact Finset.mem_filter.2 ⟨hU i hi.1 p this i this, this⟩
  have h2 : ∀ p ∈ V, ((U.filter (fun j => p ∈ T.tiles j)).card : ENNReal) * A ≤
      6 * ∑ j ∈ U.filter (fun j => p ∈ T.tiles j), volume (ctNor (T.tiles j) p) := by
    intro p hp
    obtain ⟨i, hi, hpi⟩ := hVm p hp
    set G := U.filter (fun j => p ∈ T.tiles j) with hG
    have h3 : 3 ≤ G.card := ct_three hlam hmu T i p hpi G
      (fun j hj => Finset.mem_filter.2 ⟨hU i hi p hpi.1 j hj, hj⟩)
    have h4 := ct_ptsum hlam T p G (fun j hj => (Finset.mem_filter.1 hj).2)
    rw [← hA] at h4
    set X := ∑ j ∈ G, volume (ctNor (T.tiles j) p)
    have h3' : (3 : ENNReal) ≤ (G.card : ENNReal) := by exact_mod_cast h3
    have h5 : (G.card : ENNReal) * A + 2 * (G.card * A) ≤ 6 * X + 2 * (G.card * A) := by
      calc _ = 3 * ((G.card : ENNReal) * A) := by ring
        _ ≤ 3 * (2 * X + 2 * A) := by gcongr
        _ = 6 * X + 2 * (3 * A) := by ring
        _ ≤ _ := by gcongr
    exact ENNReal.le_of_add_le_add_right (by finiteness) h5
  have h3 : ((∑ i ∈ S, (E i).card : ℕ) : ENNReal) * A ≤ ((6 * U.card : ℕ) : ENNReal) * A := by
    calc _ ≤ ((∑ p ∈ V, (U.filter (fun j => p ∈ T.tiles j)).card : ℕ) : ENNReal) * A := by gcongr
      _ = ∑ p ∈ V, ((U.filter (fun j => p ∈ T.tiles j)).card : ENNReal) * A := by
        rw [Nat.cast_sum, Finset.sum_mul]
      _ ≤ ∑ p ∈ V, 6 * ∑ j ∈ U.filter (fun j => p ∈ T.tiles j), volume (ctNor (T.tiles j) p) :=
        Finset.sum_le_sum h2
      _ = 6 * ∑ j ∈ U, ∑ p ∈ V.filter (fun p => p ∈ T.tiles j), volume (ctNor (T.tiles j) p) := by
        rw [← Finset.mul_sum]
        simp only [Finset.sum_filter]
        rw [Finset.sum_comm]
      _ ≤ 6 * ∑ j ∈ U, A := by
        gcongr with j hj
        exact ct_nsum _ _ fun p hp => (Finset.mem_filter.1 hp).2
      _ = _ := by simp; ring
  rw [ENNReal.mul_le_mul_iff_left hA0 hA1] at h3
  exact_mod_cast h3

open Metric in
lemma ct_extfin {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (T : Tiling lam mu) (i : ℕ) :
    ((T.tiles i).extremePoints ℝ).Finite := by
  by_contra hinf
  have hinf : ((T.tiles i).extremePoints ℝ).Infinite := hinf
  obtain ⟨t, ht⟩ := (T.compact i).isBounded.subset_closedBall 0
  obtain ⟨F, hF, hc⟩ := hinf.exists_subset_card_eq (6 * (ct_locfin hlam hmu T t).toFinset.card + 1)
  have := ct_count hlam hmu T {i} (ct_locfin hlam hmu T t).toFinset (fun _ => F)
    (by intro k hk p hp; rw [Finset.mem_singleton] at hk; subst hk; exact hF hp)
    (by
      intro k hk p hp j hj; rw [Finset.mem_singleton] at hk; subst hk
      simp only [Set.Finite.mem_toFinset]
      exact ⟨p, hj, ht hp⟩)
  rw [Finset.sum_singleton] at this
  omega

def ctN {lam mu : ℝ} (T : Tiling lam mu) (t : ℝ) : Set ℕ := {i | T.tiles i ⊆ Metric.closedBall 0 t}
def ctM {lam mu : ℝ} (T : Tiling lam mu) (t : ℝ) : Set ℕ := {i | (T.tiles i ∩ Metric.closedBall 0 t).Nonempty}

lemma ctNM {lam mu : ℝ} (hlam : 0 < lam) (T : Tiling lam mu) (t : ℝ) : ctN T t ⊆ ctM T t := by
  intro i hi
  obtain ⟨x, hx⟩ := ct_int hlam T i
  exact ⟨x, interior_subset hx, hi (interior_subset hx)⟩

lemma ctM_fin {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (T : Tiling lam mu) (t : ℝ) : (ctM T t).Finite :=
  ct_locfin hlam hmu T t

lemma ctN_fin {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (T : Tiling lam mu) (t : ℝ) : (ctN T t).Finite :=
  (ctM_fin hlam hmu T t).subset (ctNM hlam T t)

lemma ctN_mono {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (T : Tiling lam mu) {s t : ℝ} (h : s ≤ t) :
    (ctN T s).ncard ≤ (ctN T t).ncard :=
  Set.ncard_le_ncard (fun _ hi => Set.Subset.trans hi (Metric.closedBall_subset_closedBall h)) (ctN_fin hlam hmu T t)

lemma ctN_large {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (T : Tiling lam mu) (K : ℕ) :
    ∃ R₁ : ℝ, 0 < R₁ ∧ ∀ R, R₁ ≤ R → K ≤ (ctN T R).ncard := by
  have h : ∀ i, ∃ c : ℝ, T.tiles i ⊆ Metric.closedBall 0 c := fun i => (T.compact i).isBounded.subset_closedBall 0
  choose c hc using h
  refine ⟨1 + ∑ i ∈ Finset.range K, |c i|, by positivity, fun R hR => ?_⟩
  have : ((Finset.range K : Finset ℕ) : Set ℕ) ⊆ ctN T R := by
    intro i hi
    refine (hc i).trans (Metric.closedBall_subset_closedBall ?_)
    have := Finset.single_le_sum (f := fun i => |c i|) (fun i _ => abs_nonneg _) hi
    have := le_abs_self (c i)
    have h3 : |c i| ≤ ∑ i ∈ Finset.range K, |c i| := by assumption
    linarith
  have := Set.ncard_le_ncard this (ctN_fin hlam hmu T R)
  rwa [Set.ncard_coe_finset, Finset.card_range] at this

open Metric in
lemma ct_quad {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (T : Tiling lam mu) (t : ℝ) (ht : 0 ≤ t) :
    ((ctN T t).ncard : ℝ) * lam ^ 2 ≤ t ^ 2 := by
  rw [Set.ncard_eq_toFinset_card _ (ctN_fin hlam hmu T t)]
  apply ct_pack T _ _ _ hlam ht
  intro i hi
  have hi : T.tiles i ⊆ closedBall 0 t := by simpa [ctN] using hi
  obtain ⟨a, b, r, hr, h1, h2⟩ := T.boundedEccentricity i
  have := (closedBall_subset_closedBall hr).trans h1
  exact ⟨a, this, this.trans hi⟩

open Metric in
lemma ct_step {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (T : Tiling lam mu) (δ : ℝ) (hδ : 0 < δ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ t : ℝ, 0 < t → ((ctM T t).ncard : ℝ) ≤ (ctN T ((1 + δ) * t)).ncard + L := by
  refine ⟨((1 + δ) * (2 * mu) / δ) ^ 2, by positivity, fun t ht => ?_⟩
  have hf : (ctM T t \ ctN T ((1 + δ) * t)).Finite := (ctM_fin hlam hmu T t).subset Set.diff_subset
  have h1 : (ctM T t).ncard ≤ (ctN T ((1 + δ) * t)).ncard + (ctM T t \ ctN T ((1 + δ) * t)).ncard := by
    refine (Set.ncard_le_ncard ?_ ((ctN_fin hlam hmu T _).union hf)).trans (Set.ncard_union_le _ _)
    intro i hi
    by_cases h : i ∈ ctN T ((1 + δ) * t)
    · exact Or.inl h
    · exact Or.inr ⟨hi, h⟩
  have h2 := ct_pack T hf.toFinset (δ * t / (2 * mu)) ((1 + δ) * t) (by positivity) (by positivity) (by
    intro i hi
    obtain ⟨⟨x, hx, hxt⟩, hn⟩ := hf.mem_toFinset.1 hi
    obtain ⟨y, hy, hyt⟩ := Set.not_subset.1 hn
    obtain ⟨a, b, r, hr, h1, h2⟩ := T.boundedEccentricity i
    rw [mem_closedBall_zero_iff] at hxt hyt
    have hr' : δ * t / (2 * mu) ≤ r := by
      have e1 := h2 hx
      have e2 := h2 hy
      rw [mem_closedBall] at e1 e2
      have e3 := dist_triangle_right y x b
      have e4 := norm_le_insert' y x
      rw [dist_eq_norm] at e3
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have := ct_shrink _ (T.convex i) a b x r (δ * t / (2 * mu)) t (by positivity) hr' h1 h2 hx hxt
    have e : t + 2 * mu * (δ * t / (2 * mu)) = (1 + δ) * t := by field_simp
    rwa [e] at this)
  rw [← Set.ncard_eq_toFinset_card _ hf] at h2
  have h3 : ((ctM T t \ ctN T ((1 + δ) * t)).ncard : ℝ) ≤ ((1 + δ) * (2 * mu) / δ) ^ 2 := by
    have e : ((1 + δ) * (2 * mu) / δ) ^ 2 = ((1 + δ) * t) ^ 2 / (δ * t / (2 * mu)) ^ 2 := by field_simp
    rw [e, le_div_iff₀ (by positivity)]
    exact h2
  have h1' : ((ctM T t).ncard : ℝ) ≤ (ctN T ((1 + δ) * t)).ncard + (ctM T t \ ctN T ((1 + δ) * t)).ncard := by
    exact_mod_cast h1
  linarith

lemma ct_growth {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (T : Tiling lam mu) (ε : ℝ) (hε : 0 < ε)
    (R₀ : ℝ) : ∃ R, R₀ ≤ R ∧ ((ctM T R).ncard : ℝ) ≤ (1 + ε) * (ctN T R).ncard := by
  by_contra hcon
  push Not at hcon
  set δ := min 1 (ε / 8) with hδd
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ ≤ ε / 8 := min_le_right _ _
  have hq : (1 + δ) ^ 2 < 1 + ε / 2 := by nlinarith
  obtain ⟨L, hL0, hL⟩ := ct_step hlam hmu T δ hδ
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * L / ε)
  obtain ⟨R₁, hR₁, hN⟩ := ctN_large hlam hmu T (K + 1)
  set R := max R₀ R₁ with hR
  have hRpos : 0 < R := hR₁.trans_le (le_max_right _ _)
  have hgr : ∀ k : ℕ, (1 + ε / 2) ^ k ≤ ((ctN T ((1 + δ) ^ k * R)).ncard : ℝ) := by
    intro k
    induction k with
    | zero =>
      have := hN R (le_max_right _ _)
      simp only [pow_zero, one_mul]
      have h2 : ((K + 1 : ℕ) : ℝ) ≤ (ctN T R).ncard := by exact_mod_cast this
      push_cast at h2
      have : (0 : ℝ) ≤ K := by positivity
      linarith
    | succ k ih =>
      set t := (1 + δ) ^ k * R with ht
      have ht1 : R ≤ t := le_mul_of_one_le_left hRpos.le (one_le_pow₀ (by linarith))
      have h1 := hL t (hRpos.trans_le ht1)
      have h2 := hcon t ((le_max_left _ _).trans ht1)
      have h3 : ((K + 1 : ℕ) : ℝ) ≤ (ctN T t).ncard := by exact_mod_cast hN t ((le_max_right _ _).trans ht1)
      push_cast at h3
      rw [div_lt_iff₀ hε] at hK
      have e : (1 + δ) ^ (k + 1) * R = (1 + δ) * t := by rw [ht]; ring
      rw [e, pow_succ]
      have h4 : (1 + ε / 2) ^ k * (1 + ε / 2) ≤ (ctN T t).ncard * (1 + ε / 2) := by gcongr
      nlinarith
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (R ^ 2 / lam ^ 2) (show 1 < (1 + ε / 2) / (1 + δ) ^ 2 by
    rw [one_lt_div (by positivity)]; exact hq)
  have h1 := ct_quad hlam hmu T ((1 + δ) ^ k * R) (by positivity)
  have h2 := hgr k
  rw [div_pow, div_lt_div_iff₀ (by positivity) (by positivity)] at hk
  have h3 : (1 + ε / 2) ^ k * lam ^ 2 ≤ ((1 + δ) ^ k * R) ^ 2 := le_trans (by gcongr) h1
  have e : ((1 + δ) ^ k * R) ^ 2 = R ^ 2 * ((1 + δ) ^ 2) ^ k := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2]; ring
  linarith

lemma ct_sum {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (T : Tiling lam mu) (R : ℝ) (h : (ctN T R).Finite) :
    ∑ i ∈ h.toFinset, sideCount (T.tiles i) ≤ 6 * (ctM T R).ncard := by
  have := ct_count hlam hmu T h.toFinset (ctM_fin hlam hmu T R).toFinset (fun i => (ct_extfin hlam hmu T i).toFinset)
    (by intro i _ p hp; simpa using hp)
    (by
      intro i hi p hp j hj
      have hi : T.tiles i ⊆ Metric.closedBall 0 R := by simpa [ctN] using hi
      rw [Set.Finite.mem_toFinset]
      exact ⟨p, hj, hi hp⟩)
  rw [← Set.ncard_eq_toFinset_card _ (ctM_fin hlam hmu T R)] at this
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) this
  rw [← Set.ncard_eq_toFinset_card _ (ct_extfin hlam hmu T i)]
  rfl

end Prove2MeConvexTilingSideAverages.Proof_lower_mean

open Prove2MeConvexTilingSideAverages.Proof_lower_mean

theorem Prove2MeConvexTilingSideAverages.lower_mean (lam mu : ℝ) (hlam : 0 < lam) (hmu : 0 < mu) (T : Tiling lam mu) :
    (∀ ε : ℝ, 0 < ε → ∀ R₀ : ℝ, 0 < R₀ →
      ∃ R : ℝ, R₀ ≤ R ∧ meanSides T R ≤ 6 + ε) ∧
    (∀ i, ((T.tiles i).extremePoints ℝ).Finite) ∧
    Set.Infinite {i : ℕ | sideCount (T.tiles i) ≤ 6} := by
  classical
  refine ⟨?_, ct_extfin hlam hmu T, ?_⟩
  · intro ε hε R₀ hR₀
    obtain ⟨R, hR, h⟩ := ct_growth hlam hmu T (ε / 6) (by positivity) R₀
    refine ⟨R, hR, ?_⟩
    have hf : {i : ℕ | T.tiles i ⊆ Metric.closedBall 0 R}.Finite := ctN_fin hlam hmu T R
    unfold meanSides
    simp only
    rw [dif_pos hf]
    have h1 : ((∑ i ∈ hf.toFinset, sideCount (T.tiles i) : ℕ) : ℝ) ≤ ((6 * (ctM T R).ncard : ℕ) : ℝ) := by
      exact_mod_cast ct_sum hlam hmu T R hf
    have h2 : (ctN T R).ncard = hf.toFinset.card := Set.ncard_eq_toFinset_card _ hf
    rw [h2] at h
    push_cast at h1
    apply div_le_of_le_mul₀ (by positivity) (by positivity)
    linarith
  · intro hfin
    obtain ⟨R₁, hR₁, hN⟩ := ctN_large hlam hmu T (14 * hfin.toFinset.card + 1)
    obtain ⟨R, hR, h⟩ := ct_growth hlam hmu T (1 / 12) (by norm_num) R₁
    have hK := hN R hR
    have hf := ctN_fin hlam hmu T R
    have h1 := ct_sum hlam hmu T R hf
    have h2 : (ctN T R).ncard = hf.toFinset.card := Set.ncard_eq_toFinset_card _ hf
    have h3 : 7 * hf.toFinset.card ≤ ∑ i ∈ hf.toFinset, sideCount (T.tiles i) + 7 * hfin.toFinset.card := by
      have e1 : ∑ i ∈ hf.toFinset, 7 ≤ ∑ i ∈ hf.toFinset, (sideCount (T.tiles i) + if i ∈ hfin.toFinset then 7 else 0) := by
        refine Finset.sum_le_sum fun i _ => ?_
        split_ifs with hi
        · omega
        · have : ¬ sideCount (T.tiles i) ≤ 6 := by simpa using hi
          omega
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul] at e1
      have e2 : (hf.toFinset.filter (fun i => i ∈ hfin.toFinset)).card ≤ hfin.toFinset.card :=
        Finset.card_le_card fun i hi => (Finset.mem_filter.1 hi).2
      omega
    have h4 : (12 : ℝ) * (ctM T R).ncard ≤ 13 * (ctN T R).ncard := by linarith
    have h5 : 12 * (ctM T R).ncard ≤ 13 * (ctN T R).ncard := by exact_mod_cast h4
    omega
