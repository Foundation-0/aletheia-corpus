import AbcConjecture.NumberFields.AllDegrees.ContinuedJets

open Filter Topology
noncomputable section
namespace AbcNumberFields.DegreeFree
open AbcFoundations AbcFoundations.WittJets

namespace NearLimit
variable {L : Type} [RkLat L]

theorem dist_le_of_near {x y : Fil L} {δ : ℝ} (hδ : 0 ≤ δ) (h : Near x y δ) : dist x y ≤ δ * √(mass L) :=
  Fil.dist_le_of_le hδ (fun a => h.1 a) fun a => h.2 a

theorem isClosed_near (x : Fil L) (δ : ℝ) : IsClosed {z : Fil L | Near x z δ} := by
  have eq : {z : Fil L | Near x z δ} = {z | x.addConst (-δ) ≤ z} ∩ {z | z ≤ x.addConst δ} := by
    ext z
    refine ⟨fun h => ⟨fun a => ?_, fun a => h.2 a⟩, fun h => ⟨fun a => ?_, fun a => h.2 a⟩⟩
    · simpa only [Fil.addConst_step, sub_neg_eq_add, add_sub_cancel_right] using h.1 (a + δ)
    · simpa only [Fil.addConst_step, sub_neg_eq_add, sub_add_cancel] using h.1 (a - δ)
  rw [eq]
  exact (Fil.isClosed_le.preimage (continuous_const.prodMk continuous_id)).inter
    (Fil.isClosed_le.preimage (continuous_id.prodMk continuous_const))

theorem tendsto_div_pow (p : ℕ) [Fact p.Prime] (C : ℝ) :
    Tendsto (fun D : ℕ => C / (p : ℝ) ^ D) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by exact_mod_cast (Fact.out : p.Prime).one_lt))

theorem eq_of_near (p : ℕ) [Fact p.Prime] {y y' : Fil L} {c : ℝ}
    (h : ∀ᶠ D in atTop, Near y y' (c / (p : ℝ) ^ D)) : y = y' := by
  have lim := (tendsto_div_pow p |c|).mul_const √(mass L)
  rw [zero_mul] at lim
  refine dist_le_zero.1 (ge_of_tendsto lim ?_)
  filter_upwards [h] with D hD
  have pos : (0 : ℝ) < (p : ℝ) ^ D := pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
  exact dist_le_of_near (div_nonneg (abs_nonneg c) pos.le)
    (hD.mono (div_le_div_of_nonneg_right (le_abs_self c) pos.le))

end NearLimit

open NearLimit in
theorem nearLimit : NearLimit := by
  intro p _ M x
  refine ⟨fun ⟨c, hc⟩ => ?_, fun y y' ⟨c, hy⟩ ⟨c', hy'⟩ => ?_, fun y y' c hm hc h => ?_⟩
  · have pos : ∀ D : ℕ, (0 : ℝ) < (p : ℝ) ^ D := fun D => pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) D
    have cauchy : CauchySeq x := by
      refine Metric.cauchySeq_iff'.2 fun ε hε => ?_
      obtain ⟨D, hD, small⟩ := (hc.and ((tendsto_div_pow p |c|).mul_const √(mass (M.Sub Unit))
        |>.eventually (gt_mem_nhds (by rwa [zero_mul])))).exists
      refine ⟨D, fun D' hD' => ?_⟩
      rw [dist_comm]
      exact (dist_le_of_near (div_nonneg (abs_nonneg c) (pos D).le)
        ((hD D' hD').mono (div_le_div_of_nonneg_right (le_abs_self c) (pos D).le))).trans_lt small
    have := Fil.complete (L := M.Sub Unit)
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete cauchy
    refine ⟨y, c, ?_⟩
    filter_upwards [hc] with D hD
    exact (isClosed_near (x D) _).mem_of_tendsto hy ((eventually_ge_atTop D).mono hD)
  · refine eq_of_near p (c := c + c') ?_
    filter_upwards [hy, hy'] with D hD hD'
    simpa only [add_div] using hD.symm.trans hD'
  · have bound := dist_le_of_near hc h
    rwa [show mass (M.Sub Unit) = 1 from hm, Real.sqrt_one, mul_one] at bound

end AbcNumberFields.DegreeFree
