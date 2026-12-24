/- Reading edition
Over an infinite field, links generic inner products of saturated filtrations to fiber
and jet pairings and proves local pairing concavity and bounds for invertible g.
-/

module

public import P.Auxiliary.S.ShiftedJetsAndLocalPairings
import P.Auxiliary.S.SaturatedFiltrationGenericFibers
import P.Auxiliary.J.JetDimensionBoundsFromFiberIntersections
import P.Auxiliary.J.JetGramDifferencesAndPairingLimits

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

section EvaluationDefects
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 otherFamily2 : SaturatedFamily M) (c c' : SaturatedFiltration M)
include hg
variable [Infinite K]
omit hg in
theorem SaturatedFiltration.tendsto_fiber_gram_generic_inner :
    Tendsto (fun s : OnePoint K => pairing2 (c.eval2 (point2 s)) (c'.eval2 (point2 s))) cofinite (𝓝 (c.genericInner c')) :=
  c.genericInner_eq_intersectionPairing c' ▸ c.tendsto_inner_eval_cofinite c'
omit hg in
theorem SaturatedFiltration.generic_inner_le_fiber_gram {p : K × K} (hp : p ≠ 0) : c.genericInner c' ≤ pairing2 (c.eval2 p) (c'.eval2 p) := by
  rw [c.genericInner_eq_intersectionPairing, ← one_mul (c.intersectionPairing c')]
  exact (eval_rankScalingMap hp).scaled_intersectionPairing_le_inner (fun _ => rfl) fun _ => rfl
omit hg in
theorem SaturatedFiltration.generic_self_eq_fiber_norm_sq {p : K × K} (hp : p ≠ 0) : c.genericInner c = norm2 (c.eval2 p) ^ 2 := by
  rw [c.genericInner_eq_intersectionPairing, ← one_mul (c.intersectionPairing c)]
  exact (eval_rankScalingMap hp).scaled_self_pairing_eq_norm_sq fun _ => rfl
theorem SaturatedFiltration.mul_generic_inner_le_jet_gram (q : ℕ) : q * c.genericInner c' ≤ pairing2 (c.jets g hg q) (c'.jets g hg q) :=
  c.genericInner_eq_intersectionPairing c' ▸ (jet_rankScalingMap hg q).scaled_intersectionPairing_le_inner (fun _ => rfl) fun _ => rfl
theorem SaturatedFiltration.jet_norm_sq_eq_mul_generic_self (q : ℕ) : norm2 (c.jets g hg q) ^ 2 = q * c.genericInner c :=
  c.genericInner_eq_intersectionPairing c ▸ ((jet_rankScalingMap hg q).scaled_self_pairing_eq_norm_sq fun _ => rfl).symm
private theorem SaturatedFiltration.jet_norm_eq_sqrt_mul (q : ℕ) : norm2 (c.jets g hg q) = √q * √(c.genericInner c) := by
  rw [← Real.sqrt_mul q.cast_nonneg, ← c.jet_norm_sq_eq_mul_generic_self hg, Real.sqrt_sq (normOf_nonneg _)]
private theorem SaturatedFiltration.jet_dist_le_sqrt_mul_generic_dist (q : ℕ) : dist (c.jets g hg q) (c'.jets g hg q) ≤ √q * c.genericDist c' := by
  rw [SaturatedFiltration.genericDist, ← Real.sqrt_mul q.cast_nonneg]
  refine Real.le_sqrt_of_sq_le ?_
  rw [dist_sq_eq_norm_sq_sub_inner, c.jet_norm_sq_eq_mul_generic_self hg, c'.jet_norm_sq_eq_mul_generic_self hg]
  linarith [SaturatedFiltration.mul_generic_inner_le_jet_gram hg c c' q]
omit hg in
theorem SaturatedFiltration.exists_limit_gram_generic_fiber (z : M.F) :
    ∃ r, Tendsto (fun s : OnePoint K => pairing2 z (c.eval2 (point2 s))) cofinite (𝓝 r) := c.exists_tendsto_gram_genericFiber z
theorem SaturatedFiltration.local_pairing_add_limit_le (z z' : M.F) {r : ℝ}
    (hr : Tendsto (fun s : OnePoint K => pairing2 z' (c.eval2 (point2 s))) cofinite (𝓝 r)) :
    c.localPairing g z + r ≤ c.localPairing g (z ⊞₂ z') := by
  refine le_sub_iff_add_le'.1 (Scaling.le_of_normalized_limits (Scaling.tendsto_mul_div r) (c.tendsto_jetGramDiff_div hg z _) fun q => ?_)
  have := inner_add_le_inner_box (c.jets g hg q) (shiftedJetFiltration z q) (coordinateFiltration fun _ => z')
  rw [SaturatedFiltration.jetGramDiff, shiftedJetFiltration_box, inner_comm, inner_comm (shiftedJetFiltration z q)]
  linarith [c.mul_limit_le_gram_jets hg hr q]
set_option linter.unusedSectionVars false in
theorem SaturatedFiltration.local_pairing_le_fiber_gram (z : M.F) : c.localPairing g z ≤ pairing2 z (c.eval2 (firstRowKernelVector g)) := by
  have hp : firstRowKernelVector g ≠ 0 := fun h => hg (by
    rw [firstRowKernelVector, Prod.mk_eq_zero, neg_eq_zero] at h
    rw [Matrix.det_fin_two, h.1, h.2, zero_mul, zero_mul, sub_zero])
  have const : ∀ S, (SaturatedFamily.const S).localPairing g z = pairing2 (Filtration2.indicator2 ((SaturatedFamily.const S).eval2 (firstRowKernelVector g))) z := fun S => by
    rw [SaturatedFamily.localPairing_const hg, SaturatedFamily.eval_const2]
  have bot : pairing2 (Filtration2.indicator2 ((SaturatedFamily.const ⊥).eval2 (firstRowKernelVector g))) z = 0 := by rw [SaturatedFamily.eval_const2, Filtration2.indicator_bot, inner_zero_left2]
  rw [c.pairing_eq_stepIntegral (by rw [SaturatedFamily.localPairing_const hg, Filtration2.inner_indicator_top]), inner_comm,
    (eval_rankScalingMap hp).inner_eq_stepIntegral (c := c) (fun _ => rfl)]
  exact c.stepIntegral_mono ((const _).trans bot) bot (const _) fun a => (c.step a).local_pairing_le_fiber_gram hg z
theorem SaturatedFiltration.local_pairing_mixed_diff_le (z z' : M.F) :
    (c.localPairing g z - c.localPairing g z') - (c'.localPairing g z - c'.localPairing g z') ≤ dist z z' * c.genericDist c' := by
  refine Scaling.le_of_normalized_limits (u := fun q => c.jetGramDiff hg z' z q - c'.jetGramDiff hg z' z q) ?_ (Scaling.tendsto_mul_div _) fun q => ?_
  · simpa only [sub_div] using (c.tendsto_jetGramDiff_div hg z' z).sub (c'.tendsto_jetGramDiff_div hg z' z)
  have := (inner_four_point_le (shiftedJetFiltration z q) (shiftedJetFiltration z' q) _ _).trans
    (mul_le_mul_of_nonneg_left (SaturatedFiltration.jet_dist_le_sqrt_mul_generic_dist hg c c' q) dist_nonneg)
  rw [dist_shiftedJetFiltration, Scaling.sqrt_mul_mul_sqrt_mul] at this
  rw [SaturatedFiltration.jetGramDiff, SaturatedFiltration.jetGramDiff]
  linarith
theorem SaturatedFiltration.local_pairing_sub_le_dist_mul_norm (z z' : M.F) : c.localPairing g z - c.localPairing g z' ≤ dist z z' * √(c.genericInner c) := by
  refine Scaling.le_of_normalized_limits (c.tendsto_jetGramDiff_div hg z' z) (Scaling.tendsto_mul_div _) fun q => ?_
  rw [SaturatedFiltration.jetGramDiff, inner_comm, inner_comm (shiftedJetFiltration z' q), ← Scaling.sqrt_mul_mul_sqrt_mul, ← dist_shiftedJetFiltration, ← c.jet_norm_eq_sqrt_mul hg, mul_comm]
  exact inner_sub_le_norm_mul_dist _ _ _
set_option linter.unusedSectionVars false in
theorem SaturatedFiltration.local_pairing_concave : isGeodesicConcave (c.localPairing g) := fun z z' t ht => by
  refine le_of_tendsto_of_tendsto' (((c.tendsto_localPairing hg z).const_mul _).add ((c.tendsto_localPairing hg z').const_mul _))
    (c.tendsto_localPairing hg _) fun q => ?_
  have := geodesic_concave_inner (c.jets g hg q) (shiftedJetFiltration z q) (shiftedJetFiltration z' q) t ht
  simp only [← mul_div_assoc, ← add_div, shiftedJetFiltration_geodesic z z' q ht, inner_comm _ (c.jets g hg q)]
  exact div_le_div_of_nonneg_right (by linarith) q.cast_nonneg
theorem SaturatedFiltration.local_pairing_diff_lower_bound (z z' : M.F) :
    c.genericInner c' - √(dist z z' ^ 2 + c.genericInner c - 2 * (c.localPairing g z' - c.localPairing g z)) * √(c'.genericInner c') ≤
      c'.localPairing g z' - c'.localPairing g z := by
  refine le_of_tendsto_of_tendsto (((((c.tendsto_jetGramDiff_div hg z z').const_mul 2).const_sub _).sqrt.mul_const _).const_sub _)
    (c'.tendsto_jetGramDiff_div hg z z') ?_
  filter_upwards [eventually_gt_atTop 0] with q hq
  have pos : (0 : ℝ) < q := by exact_mod_cast hq
  have hJetsRel := Scaling.gram_sub_sqrt_mul_norm_le_gram_sub (shiftedJetFiltration z q) (shiftedJetFiltration z' q) (c.jets g hg q) (c'.jets g hg q)
  have root : dist (shiftedJetFiltration z q) (shiftedJetFiltration z' q) ^ 2 + norm2 (c.jets g hg q) ^ 2 - 2 * c.jetGramDiff hg z z' q =
      q * (dist z z' ^ 2 + c.genericInner c - 2 * (c.jetGramDiff hg z z' q / q)) := by
    rw [dist_shiftedJetFiltration_sq, c.jet_norm_sq_eq_mul_generic_self hg]
    field_simp
  rw [← SaturatedFiltration.jetGramDiff, ← SaturatedFiltration.jetGramDiff, root, Real.sqrt_mul pos.le, c'.jet_norm_eq_sqrt_mul hg, Scaling.sqrt_mul_mul_sqrt_mul] at hJetsRel
  rw [le_div_iff₀' pos]
  linarith [SaturatedFiltration.mul_generic_inner_le_jet_gram hg c c' q]
set_option linter.unusedSectionVars false in
set_option linter.unusedVariables false in
theorem SaturatedFamily.local_pairing_sub_le (h : 𝔟.HasFiniteDegree) (h' : otherFamily2.HasFiniteDegree) (z : M.F) :
    𝔟.localPairing g z - otherFamily2.localPairing g z ≤ norm2 z * √(𝔟.growthRate + otherFamily2.growthRate - 2 * (𝔟.inf2 otherFamily2).growthRate) := by
  refine Scaling.le_of_normalized_limits (u := fun q => 𝔟.jetPairing g z q - otherFamily2.jetPairing g z q) ?_ (Scaling.tendsto_mul_div _) fun q => ?_
  · simpa only [sub_div] using (𝔟.tendsto_jetPairing_div hg z).sub (otherFamily2.tendsto_jetPairing_div hg z)
  have hDistJetsLe : dist (Filtration2.indicator2 (𝔟.jets g q)) (Filtration2.indicator2 (otherFamily2.jets g q)) ≤ √q * √(𝔟.growthRate + otherFamily2.growthRate - 2 * (𝔟.inf2 otherFamily2).growthRate) := by
    rw [← Real.sqrt_mul q.cast_nonneg]
    refine Real.le_sqrt_of_sq_le ?_
    rw [dist_sq_eq_norm_sq_sub_inner, Filtration2.norm_indicator_sq, Filtration2.norm_indicator_sq, Filtration2.inner_indicator_indicator, (jet_rankScalingMap hg q).val_eq,
      (jet_rankScalingMap hg q).val_eq]
    linarith [(jet_rankScalingMap hg q).scaled_inter_rank_le_val_inf 𝔟 otherFamily2]
  have := (inner_four_point_le (shiftedJetFiltration z q) (shiftedJetFiltration 0 q) _ _).trans (mul_le_mul_of_nonneg_left hDistJetsLe dist_nonneg)
  rw [dist_shiftedJetFiltration, Scaling.sqrt_mul_mul_sqrt_mul] at this
  rw [SaturatedFamily.jetPairing, SaturatedFamily.jetPairing, norm2]
  linarith
theorem truncated_local_pairing_bounds (c : SaturatedFiltration M) (z : M.F) (R : ℕ) (hz : IsIntegerStep z R) :
    limUnder cofinite (fun s : K => pairing2 z (c.eval2 (s, 1))) ≤ c.truncatedLocalPairing g z R ∧
      c.truncatedLocalPairing g z R ≤ pairing2 z (c.eval2 (-g 0 1, g 0 0)) := by
  obtain ⟨r, hr⟩ := c.exists_limit_gram_generic_fiber z
  have zero : c.localPairing g 0 = 0 := by simp [SaturatedFiltration.localPairing, SaturatedFamily.extension_zero hg, Filtration2.first_moment_eq_zero2]
  rw [← c.localPairing_eq_truncated hg hz, (tendsto_affine_of_onePoint (F := fun p => pairing2 z (c.eval2 p)) hr).limUnder_eq]
  exact ⟨by simpa only [zero, zero_add, zero_box] using c.local_pairing_add_limit_le hg 0 z hr, c.local_pairing_le_fiber_gram hg z⟩
end EvaluationDefects
end LocalModels
end AuxiliaryTheory
