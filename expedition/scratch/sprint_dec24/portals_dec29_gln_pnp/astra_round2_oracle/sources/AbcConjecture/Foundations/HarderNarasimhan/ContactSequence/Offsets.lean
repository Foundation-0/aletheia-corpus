module

public import AbcConjecture.Foundations.HarderNarasimhan.ContactSequence.SequenceLaws

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
open HCone Hadamard
namespace HarderNarasimhan
variable {K : Type} [Field K] {M : FiniteLengthSystem.{0} K}

abbrev floorAt (z : M.F) (θ : ℝ) : M.F := (z.addConst θ).round 1 0 one_pos

theorem floorAt_step (z : M.F) (θ a : ℝ) : (floorAt z θ).step a = z.step (⌈a⌉ - θ) := by simp

theorem isIntegerLabel_clip_floorAt (z : M.F) (θ : ℝ) (n : ℕ) : IsIntegerLabel ((floorAt z θ).clip n) n := by
  refine ⟨fun a => ?_, (Fil.within_clip_self _ n).low _ le_rfl, (Fil.within_clip_self _ n).high _ (by simp)⟩
  have low : ((⌈a⌉ : ℤ) : ℝ) ≤ -n ↔ a ≤ -n := by exact_mod_cast Int.ceil_le (z := -n)
  have high : ((⌈a⌉ : ℤ) : ℝ) ≤ n ↔ a ≤ n := by exact_mod_cast Int.ceil_le (z := n)
  simp only [Fil.step_clip_eq_ite, floorAt_step, NNReal.coe_natCast, low, high, Int.ceil_intCast]

theorem clip_step_le_clip_step {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) (A : ℝ≥0) (a : ℝ) :
    (z.clip A).step a ≤ (z'.clip A).step a := by
  simp only [Fil.step_clip_eq_ite]
  split_ifs
  exacts [le_rfl, h a, le_rfl]

theorem norm_clip_floorAt_le (z : M.F) {θ : ℝ} (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) (n : ℕ) :
    nrm ((floorAt z θ).clip n) ≤ √M.mass + (nrm z + √M.mass) := by
  have clip := (Fil.lipschitzWith_one_clip (n : ℝ≥0)).dist_le_mul (floorAt z θ) 0
  rw [(Fil.within_zero.mono (NNReal.coe_nonneg _)).clip_eq_self, NNReal.coe_one, one_mul] at clip
  have round := Fil.dist_round (θ := 0) one_pos (z.addConst θ)
  rw [one_mul, dist_comm] at round
  have const : nrm ((0 : M.F).addConst θ) ≤ √M.mass := by
    refine Real.le_sqrt_of_sq_le ?_
    rw [Fil.zero_addConst]
    have := Fil.nrm_sq_le_of_range (x := (Fil.const θ : M.F)) (R := 1)
      (Fil.const_step_of_le (by linarith [hθ.1])) fun a ha => Fil.const_step_of_lt (hθ.2.trans_lt ha)
    rwa [one_pow, one_mul] at this
  exact clip.trans ((dist_triangle4 _ (z.addConst θ) ((0 : M.F).addConst θ) _).trans
    ((add_assoc _ _ _).trans_le (add_le_add round (add_le_add (Fil.dist_addConst z 0 θ).le const))))

namespace Subbundle₂
variable (𝔟 : Subbundle₂ M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0)
include hg

theorem con_of_intLab {z : M.F} {R : ℕ} (hz : IsIntegerLabel z R) : 𝔟.con g z = 𝔟.conInt g z R := by
  rw [𝔟.con_eq_window hg (within_of_intLab hz), intervalIntegral.integral_congr_ae (g := fun _ => 𝔟.conInt g z R)
    (.of_forall fun a ha => ?_)]
  · simp
  rw [Set.uIoc_of_le (by linarith)] at ha
  have step : ∀ i : ℕ, z.step (a - i) = z.step (R - i) := fun i => by
    rw [hz.1, Int.ceil_sub_natCast, show ⌈a⌉ = R from Int.ceil_eq_iff.2 (by exact_mod_cast ha)]
    norm_cast
  simp only [stepLen, step]
  rfl

theorem con_le_con {z z' : M.F} (h : ∀ a, z.step a ≤ z'.step a) : 𝔟.con g z ≤ 𝔟.con g z' :=
  le_of_tendsto_of_tendsto' (𝔟.tendsto_conSeq hg z) (𝔟.tendsto_conSeq hg z') fun q =>
    div_le_div_of_nonneg_right (𝔟.conSeq_mono h q) q.cast_nonneg

theorem con_zero_eq : 𝔟.con g 0 = 0 :=
  tendsto_nhds_unique (𝔟.tendsto_conSeq hg 0) (by simp [conSeq_zero])

theorem tendsto_contact_clip (z : M.F) : Tendsto (fun n : ℕ => 𝔟.con g (z.clip n)) atTop (𝓝 (𝔟.con g z)) := by
  have lim := (Fil.tendsto_dist_clip z).const_mul √𝔟.rk
  rw [mul_zero] at lim
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
  rw [dist_comm]
  exact 𝔟.abs_con_sub_le hg _ _

theorem contact_clip_eq_integral (z : M.F) (n : ℕ) :
    𝔟.con g (z.clip n) = ∫ θ in (0 : ℝ)..1, 𝔟.con g ((floorAt z θ).clip n) := by
  have flip := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1)
    (fun a => 𝔟.stepLen g (2 * n) (z.clip n) a - n * 𝔟.rk) n
  rw [sub_zero] at flip
  rw [𝔟.con_eq_window hg (R := n) (Fil.within_clip_self z n), ← flip]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (1 : ℝ))] with θ h1 hθ
  rw [Set.uIoc_of_le zero_le_one] at hθ
  have lt : θ < 1 := hθ.2.lt_of_ne h1
  rw [𝔟.con_of_intLab hg (isIntegerLabel_clip_floorAt z θ n), conInt, stepLen, jetLen, filtrationLattice]
  congr 4
  funext i
  have hi : ((i : ℕ) : ℝ) + 1 ≤ 2 * n := by exact_mod_cast i.2
  have i0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  simp only [Fil.step_clip_eq_ite, floorAt_step, NNReal.coe_natCast]
  rw [ite_eq_right (by linarith), ite_eq_left (by linarith [hθ.1]), ite_eq_right (by linarith),
    ite_eq_left (by linarith), Int.ceil_sub_natCast, Int.ceil_natCast]
  congr 1
  push_cast
  ring

theorem con_eq_integral_floorAt (z : M.F) : 𝔟.con g z = ∫ θ in (0 : ℝ)..1, 𝔟.con g (floorAt z θ) := by
  refine tendsto_nhds_unique (𝔟.tendsto_contact_clip hg z) ?_
  simp only [𝔟.contact_clip_eq_integral hg z]
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => √𝔟.rk * (√M.mass + (nrm z + √M.mass))) (.of_forall fun n => ?_)
    (.of_forall fun n => .of_forall fun θ hθ => ?_) intervalIntegrable_const
    (.of_forall fun θ _ => 𝔟.tendsto_contact_clip hg _)
  · refine (Monotone.measurable fun θ θ' h => 𝔟.con_le_con hg (clip_step_le_clip_step (fun a => ?_) _)).aestronglyMeasurable
    rw [floorAt_step, floorAt_step]
    exact z.anti (sub_le_sub_left h _)
  · rw [Set.uIoc_of_le zero_le_one] at hθ
    have := 𝔟.abs_con_sub_le hg ((floorAt z θ).clip n) 0
    rw [𝔟.con_zero_eq hg, sub_zero] at this
    exact this.trans (mul_le_mul_of_nonneg_left (norm_clip_floorAt_le z hθ n) (Real.sqrt_nonneg _))

theorem con_of_unit_range {z : M.F} (h₀ : ∀ a ≤ 0, z.step a = ⊤) (h₁ : ∀ a > 1, z.step a = ⊥) :
    𝔟.con g z = ip (Fil.ind (𝔟.fib (zeroPt g))) z := by
  have hz : z.Within (1 : ℕ) := ⟨fun a ha => h₀ a (by simp at ha; linarith), fun a ha => h₁ a (by simpa using ha)⟩
  rw [𝔟.con_eq_window hg hz, Fil.inner_ind_eq_integral₂, Nat.cast_one, sub_self,
    intervalIntegral.integral_of_le zero_le_one]
  refine (setIntegral_congr_fun measurableSet_Ioc fun a ha => ?_).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun a ha => ?_)
  · rw [stepLen, 𝔟.jetLen_succ_of_top hg (q := 1) (h₀ _ (by simpa using ha.2)), 𝔟.jetLen_one hg,
      ite_eq_right ha.1.not_ge]
    simp [FiniteLengthSystem.val_eq_length]
  · rcases le_or_gt a 0 with h | h
    · rw [h₀ a h, inf_top_eq, ite_eq_left h, sub_self]
    · rw [h₁ a (not_le.1 fun h' => ha ⟨h, h'⟩), inf_bot_eq, ite_eq_right h.not_ge, RkLat.val_bot, sub_zero]

end Subbundle₂

theorem Curve.conSeq_eq_integral (c : Curve M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) (q : ℕ) :
    Integrable (fun a => (c.step a).conSeq g z q - if a ≤ 0 then z.mean * q else 0) ∧
    ip (jetLabel z q) (c.jet g hg q) - ip (jetLabel (0 : M.F) q) (c.jet g hg q) =
      ∫ a, ((c.step a).conSeq g z q - if a ≤ 0 then z.mean * q else 0) := by
  have mean : (jetLabel z q).mean - (jetLabel (0 : M.F) q).mean = z.mean * q := by
    have := Subbundle₂.conSeq_const hg ⊤ z q
    rw [Subbundle₂.conSeq, Subbundle₂.const_jet _ hg, directSumSub_top, coneInner_comm, coneInner_comm (jetLabel 0 q)] at this
    simpa only [Fil.ind_top, Fil.inner_const_left, one_mul] using this
  have e : ∀ a, ((c.step a).conSeq g z q - if a ≤ 0 then z.mean * q else 0) =
      (ip (Fil.ind ((c.jet g hg q).step a)) (jetLabel z q) - if a ≤ 0 then (jetLabel z q).mean else 0) -
      (ip (Fil.ind ((c.jet g hg q).step a)) (jetLabel 0 q) - if a ≤ 0 then (jetLabel (0 : M.F) q).mean else 0) := by
    intro a
    rw [Subbundle₂.conSeq, coneInner_comm, coneInner_comm (jetLabel 0 q), ← mean]
    change _ = ip (Fil.ind ((c.step a).jet g q)) _ - _ - (ip (Fil.ind ((c.step a).jet g q)) _ - _)
    split_ifs <;> ring
  simp only [e]
  refine ⟨(Fil.integrable_layer _ _).sub (Fil.integrable_layer _ _), ?_⟩
  rw [integral_sub (Fil.integrable_layer _ _) (Fil.integrable_layer _ _), ← Fil.inner_eq_integral_steps₂, ← Fil.inner_eq_integral_steps₂,
    coneInner_comm, coneInner_comm (jetLabel 0 q)]

theorem Curve.tendsto_integral_conSeq (c : Curve M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (z : M.F) :
    Tendsto (fun q : ℕ => ∫ a, ((c.step a).conSeq g z q - if a ≤ 0 then z.mean * q else 0) / q) atTop
      (𝓝 (c.con g z)) := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have e : c.con g z = ∫ a, ((c.step a).con g z - if a ≤ 0 then z.mean else 0) := by
    refine integral_congr_ae ?_
    filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
    simp only [le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]
  have div : ∀ q : ℕ, 0 < q → ∀ a, ((c.step a).conSeq g z q - if a ≤ 0 then z.mean * q else 0) / q =
      (c.step a).conSeq g z q / q - if a ≤ 0 then z.mean else 0 := fun q hq a => by
    rw [sub_div, ite_div, zero_div, mul_div_cancel_right₀ _ (by positivity)]
  rw [e]
  refine tendsto_integral_filter_of_dominated_convergence
    ((Set.Icc (min lo 0) (max hi 1)).indicator fun _ => √M.mass * nrm z + |z.mean|)
    (.of_forall fun q => ((c.conSeq_eq_integral hg z q).1.div_const _).aestronglyMeasurable) ?_
    ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc) (.of_forall fun a => ?_)
  · filter_upwards [eventually_gt_atTop 0] with q hq
    refine .of_forall fun a => ?_
    by_cases ha : a ∈ Set.Icc (min lo 0) (max hi 1)
    · have lip := (c.step a).abs_conSeq_div_sub_le hg z 0 q
      rw [Subbundle₂.conSeq_zero, zero_div, sub_zero] at lip
      rw [div q hq, Set.indicator_of_mem ha]
      refine (abs_sub _ _).trans (add_le_add (lip.trans ?_) (by split_ifs <;> simp))
      exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (c.step a).rk_le_mass) dist_nonneg
    rw [Set.indicator_of_notMem ha, norm_le_zero_iff, div_eq_zero_iff]
    left
    rcases not_and_or.1 ha with h | h
    · rw [not_le, lt_min_iff] at h
      have top : c.step a = Subbundle₂.const ⊤ :=
        le_antisymm (fun e => le_top.trans (Subbundle₂.const_top e).ge) (hlo ▸ c.anti h.1.le)
      rw [top, Subbundle₂.conSeq_const hg, ite_eq_left h.2.le, Fil.ind_top, Fil.inner_const_left, one_mul, sub_self]
    · rw [not_le, max_lt_iff] at h
      have bot : c.step a = Subbundle₂.const ⊥ := le_antisymm (hhi ▸ c.anti h.1.le) fun e => (Subbundle₂.const_bot e).le.trans bot_le
      rw [bot, Subbundle₂.conSeq_const hg, ite_eq_right (by linarith [h.2]), Fil.ind_bot, coneInner_zero_left, zero_mul, sub_self]
  · refine (((c.step a).tendsto_conSeq hg z).sub_const _).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with q hq using (div q hq a).symm

end HarderNarasimhan
end AbcFoundations
