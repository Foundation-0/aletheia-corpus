/- Reading edition
For invertible g, localPairing is the average over shifted discretizations. For steps ⊤ on a
≤ 0 and ⊥ on a > 1 it equals a Gram pairing with the indicator of the kernel-vector fiber.
The centered jet integrals divided by q converge to the saturated filtration pairing.
-/

module

public import P.Auxiliary.S.SaturatedFamilyJetEnergy

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory
open MetricCone CompleteCATZeroSpace
namespace LocalModels
variable {K : Type} [Field K] {M : FiniteRankModel.{0} K}

abbrev shiftDiscretize (z : M.F) (θ : ℝ) : M.F := (z.translate2 θ).discretize 1 0 one_pos

theorem shiftDiscretize_step (z : M.F) (θ a : ℝ) : (shiftDiscretize z θ).step a = z.step (⌈a⌉ - θ) := by simp

theorem truncate_discretize_isIntegerStep (z : M.F) (θ : ℝ) (n : ℕ) : IsIntegerStep ((shiftDiscretize z θ).truncate2 n) n := by
  refine ⟨fun a => ?_, (Filtration2.truncate_supportedIn _ n).low _ le_rfl, (Filtration2.truncate_supportedIn _ n).high _ (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -n ↔ a ≤ -n := by exact_mod_cast Int.ceil_le (z := -n)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le (z := n)
  simp only [Filtration2.step_truncate, shiftDiscretize_step, NNReal.coe_natCast, low, high, Int.ceil_intCast]

theorem truncate_step_mono {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (A : ℝ≥0) (a : ℝ) :
    (z.truncate2 A).step a ≤ (z'.truncate2 A).step a := by
  simp only [Filtration2.step_truncate]
  split_ifs
  exacts [le_rfl, h a, le_rfl]

theorem norm_truncate_discretize_le (z : M.F) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    norm2 ((shiftDiscretize z θ).truncate2 n) ≤ √M.mass2 + (norm2 z + √M.mass2) := by
  have clip := (Filtration2.lipschitz_truncate (n : ℝ≥0)).dist_le_mul (shiftDiscretize z θ) 0
  rw [(Filtration2.zero_bounded.mono (NNReal.coe_nonneg _)).truncate_eq_self, NNReal.coe_one, one_mul] at clip
  have round := Filtration2.dist_discretize_le (θ := 0) one_pos (z.translate2 θ)
  rw [one_mul, dist_comm] at round
  have const : norm2 ((0 : M.F).translate2 θ) ≤ √M.mass2 := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [Filtration2.zero_translate]
    have := Filtration2.norm_sq_le_of_step_bounds (x := (Filtration2.const θ : M.F)) (R := 1)
      (Filtration2.step_const_of_le (by linarith [hθ.1])) fun a ha => Filtration2.step_const_of_lt (hθ.2.trans_lt ha)
    rwa [one_pow, one_mul] at this
  exact clip.trans ((dist_triangle4 _ (z.translate2 θ) ((0 : M.F).translate2 θ) _).trans
    ((add_assoc _ _ _).trans_le (add_le_add round (add_le_add (Filtration2.dist_translate_translate z 0 θ).le const))))

namespace SaturatedFamily
variable (𝔟 : SaturatedFamily M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem localPairing_eq_truncated_of_integer {z : M.F} {R : ℕ} (hz : IsIntegerStep z R) : 𝔟.localPairing g z =
    𝔟.truncatedLocalPairing g z R := by
  rw [𝔟.localPairing_eq_integral_of_bounded hg (bounded_of_integerStep hz), intervalIntegral.integral_congr_ae (g :=
      fun _ => 𝔟.truncatedLocalPairing g z R)
    (.of_forall fun a ha => ?_)]
  · simp
  rw [Set.uIoc_of_le (by linarith)] at ha
  have step : ∀ i : ℕ, z.step (a - i) = z.step (R - i) := fun i => by
    rw [hz.1, Int.ceil_sub_natCast, show ⌈a⌉ = R from Int.ceil_eq_iff.2 (by exact_mod_cast ha)]
    norm_cast
  simp only [jetProfile, step]
  rfl

theorem localPairing_mono {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.localPairing g z ≤ 𝔟.localPairing g z' :=
  le_of_tendsto_of_tendsto' (𝔟.tendsto_jetPairing_div hg z) (𝔟.tendsto_jetPairing_div hg z') fun q =>
    div_le_div_of_nonneg_right (𝔟.jetEnergy_mono h q) q.cast_nonneg

theorem localPairing_zero : 𝔟.localPairing g 0 = 0 :=
  tendsto_nhds_unique (𝔟.tendsto_jetPairing_div hg 0) (by simp [jetPairing_zero])

theorem tendsto_localPairing_truncate (z : M.F) : Tendsto (fun n : ℕ => 𝔟.localPairing g (z.truncate2 n)) atTop
    (𝓝 (𝔟.localPairing g z)) := by
  have lim := (Filtration2.tendsto_dist_truncate z).const_mul √𝔟.growthRate
  rw [mul_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
  rw [dist_comm]
  exact 𝔟.localPairing_sub_le hg _ _

theorem localPairing_truncate_eq_average (z : M.F) (n : ℕ) :
    𝔟.localPairing g (z.truncate2 n) = ∫ θ in (0 : ℝ)..1, 𝔟.localPairing g ((shiftDiscretize z θ).truncate2 n) := by
  have flip := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun a => 𝔟.jetProfile g (2 * n) (z.truncate2 n) a - n * 𝔟.growthRate) n
  rw [sub_zero] at flip
  rw [𝔟.localPairing_eq_integral_of_bounded hg (R := n) (Filtration2.truncate_supportedIn z n), ← flip]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with θ h1 hθ
  rw [Set.uIoc_of_le zero_le_one] at hθ
  have lt : θ < 1 := hθ.2.lt_of_ne h1
  rw [𝔟.localPairing_eq_truncated_of_integer hg (truncate_discretize_isIntegerStep z θ n), truncatedLocalPairing,
      jetProfile, jetIntersectionDim, jetStepSpace]
  congr 4
  funext i
  have hi : ((i : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast i.2
  have i0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  simp only [Filtration2.step_truncate, shiftDiscretize_step, NNReal.coe_natCast]
  rw [ite_eq_right (by linarith), ite_eq_left (by linarith [hθ.1]), ite_eq_right (by linarith),
    ite_eq_left (by linarith), Int.ceil_sub_natCast, Int.ceil_natCast]
  congr 1
  push_cast
  ring

theorem localPairing_eq_discretized_average (z : M.F) : 𝔟.localPairing g z = ∫ θ in (0 : ℝ)..1,
    𝔟.localPairing g (shiftDiscretize z θ) := by
  refine tendsto_nhds_unique (𝔟.tendsto_localPairing_truncate hg z) ?_
  simp only [𝔟.localPairing_truncate_eq_average hg z]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => √𝔟.growthRate * (√M.mass2 + (norm2 z + √M.mass2))) (.of_forall fun n => ?_)
    (.of_forall fun n => .of_forall fun θ hθ => ?_) intervalIntegrable_const
    (.of_forall fun θ _ => 𝔟.tendsto_localPairing_truncate hg _)
  · refine (Monotone.measurable fun θ θ' h => 𝔟.localPairing_mono hg (truncate_step_mono (fun a => ?_) _)).aestronglyMeasurable
    rw [shiftDiscretize_step, shiftDiscretize_step]
    exact z.anti (sub_le_sub_left h _)
  · rw [Set.uIoc_of_le zero_le_one] at hθ
    have := 𝔟.localPairing_sub_le hg ((shiftDiscretize z θ).truncate2 n) 0
    rw [𝔟.localPairing_zero hg, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (norm_truncate_discretize_le z hθ n) (Real.sqrt_nonneg _))

theorem localPairing_eq_genericFiber_gram {z : M.F} (h₀ : ∀ a ≤ 0, z.step a = ⊤) (h₁ : ∀ a > 1, z.step a = ⊥) :
    𝔟.localPairing g z = pairing2 (Filtration2.indicator2 (𝔟.eval2 (firstRowKernelVector g))) z := by
  have hz : z.SupportedIn (1 : ℕ) := ⟨fun a ha => h₀ a (by simp at ha; linarith), fun a ha => h₁ a (by simpa using ha)⟩
  rw [𝔟.localPairing_eq_integral_of_bounded hg hz, Filtration2.inner_indicator_eq_integral, Nat.cast_one, sub_self,
    intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => ?_)
  · rw [jetProfile, 𝔟.jet_intersection_dim_succ_of_top hg (q := 1) (h₀ _ (by simpa using ha.2)), 𝔟.jet_intersection_dim_one hg,
      ite_eq_right ha.1.not_ge]
    simp [FiniteRankModel.val_eq_dim]
  · rcases le_or_gt a 0 with h | h
    · rw [h₀ a h, inf_top_eq, ite_eq_left h, sub_self]
    · rw [h₁ a (not_le.1 fun h' => ha ⟨h, h'⟩), inf_bot_eq, ite_eq_right h.not_ge, CompleteValuedLattice.val_bot, sub_zero]

end SaturatedFamily

theorem SaturatedFiltration.jetPairing_eq_integral (c : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K}
    (hg : g.det ≠ 0) (z : M.F) (q : ℕ) :
    Integrable (fun a => (c.step a).jetPairing g z q - if a ≤ 0 then z.firstMoment * q else 0) ∧
    pairing2 (shiftedJetFiltration z q) (c.jets g hg q) - pairing2 (shiftedJetFiltration (0 : M.F) q) (c.jets g hg q) =
      ∫ a, ((c.step a).jetPairing g z q - if a ≤ 0 then z.firstMoment * q else 0) := by
  have mean : (shiftedJetFiltration z q).firstMoment - (shiftedJetFiltration (0 : M.F) q).firstMoment = z.firstMoment * q := by
    have := SaturatedFamily.jetEnergy_const hg ⊤ z q
    rw [SaturatedFamily.jetPairing, SaturatedFamily.jet_const _ hg, productSub_top, inner_comm,
        inner_comm (shiftedJetFiltration 0 q)] at this
    simpa only [Filtration2.indicator_top, Filtration2.inner_const_left, one_mul] using this
  have e : ∀ a, ((c.step a).jetPairing g z q - if a ≤ 0 then z.firstMoment * q else 0) =
      (pairing2 (Filtration2.indicator2 ((c.jets g hg q).step a)) (shiftedJetFiltration z q) - if a ≤
          0 then (shiftedJetFiltration z q).firstMoment else 0) -
      (pairing2 (Filtration2.indicator2 ((c.jets g hg q).step a)) (shiftedJetFiltration 0 q) - if a ≤
          0 then (shiftedJetFiltration (0 : M.F) q).firstMoment else 0) := by
    intro a
    rw [SaturatedFamily.jetPairing, inner_comm, inner_comm (shiftedJetFiltration 0 q), ← mean]
    change _ = pairing2 (Filtration2.indicator2 ((c.step a).jets g q)) _ - _ - (pairing2 (Filtration2.indicator2
        ((c.step a).jets g q)) _ - _)
    split_ifs <;> ring
  simp only [e]
  refine ⟨(Filtration2.integrable_centered_inner_step _ _).sub (Filtration2.integrable_centered_inner_step _ _), ?_⟩
  rw [integral_sub (Filtration2.integrable_centered_inner_step _ _) (Filtration2.integrable_centered_inner_step _ _),
      ← Filtration2.inner_eq_integral_centered_step, ← Filtration2.inner_eq_integral_centered_step,
    inner_comm, inner_comm (shiftedJetFiltration 0 q)]

theorem SaturatedFiltration.tendsto_normalized_jet_integral (c : SaturatedFiltration M) {g : Matrix (Fin 2)
    (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    Tendsto (fun q : ℕ => ∫ a, ((c.step a).jetPairing g z q - if a ≤ 0 then z.firstMoment * q else 0) / q) atTop
      (𝓝 (c.localPairing g z)) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have e : c.localPairing g z = ∫ a, ((c.step a).localPairing g z - if a ≤ 0 then z.firstMoment else 0) := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    simp only [le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]
  have div : ∀ q : ℕ, 0 < q → ∀ a, ((c.step a).jetPairing g z q - if a ≤ 0 then z.firstMoment * q else 0) / q =
      (c.step a).jetPairing g z q / q - if a ≤ 0 then z.firstMoment else 0 := fun q hq a => by
    rw [sub_div, ite_div, zero_div, mul_div_cancel_right₀ _ (by positivity)]
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence
    ((Set.Icc (min lo 0) (max hi 1)).indicator fun _ => √M.mass2 * norm2 z + |z.firstMoment|)
    (.of_forall fun q => ((c.jetPairing_eq_integral hg z q).1.div_const _).aestronglyMeasurable) ?_
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc) (.of_forall fun a => ?_)
  · filter_upwards [eventually_gt_atTop 0] with q hq
    refine .of_forall fun a => ?_
    by_cases ha : a ∈ Set.Icc (min lo 0) (max hi 1)
    · have hJetPairingLe := (c.step a).normalized_jetPairing_sub_le hg z 0 q
      rw [SaturatedFamily.jetPairing_zero, zero_div, sub_zero] at hJetPairingLe
      rw [div q hq, Set.indicator_of_mem ha]
      refine (abs_sub _ _).trans (add_le_add (hJetPairingLe.trans ?_) (by split_ifs <;> simp))
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (c.step a).growthRate_le_mass) dist_nonneg
    rw [Set.indicator_of_notMem ha, norm_le_zero_iff, div_eq_zero_iff]
    left
    rcases not_and_or.1 ha with h | h
    · rw [not_le, lt_min_iff] at h
      have top : c.step a = SaturatedFamily.const ⊤ :=
        le_antisymm (fun e => le_top.trans (SaturatedFamily.const_top_apply e).ge) (hlo ▸ c.anti h.1.le)
      rw [top, SaturatedFamily.jetEnergy_const hg, ite_eq_left h.2.le, Filtration2.indicator_top,
          Filtration2.inner_const_left, one_mul, sub_self]
    · rw [not_le, max_lt_iff] at h
      have bot : c.step a = SaturatedFamily.const ⊥ := le_antisymm (hhi ▸ c.anti h.1.le) fun e =>
          (SaturatedFamily.const_bot_apply e).le.trans bot_le
      rw [bot, SaturatedFamily.jetEnergy_const hg, ite_eq_right (by linarith [h.2]), Filtration2.indicator_bot,
          inner_zero_left2, zero_mul, sub_self]
  · refine (((c.step a).tendsto_jetPairing_div hg z).sub_const _).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq using (div q hq a).symm

end LocalModels
end AuxiliaryTheory
