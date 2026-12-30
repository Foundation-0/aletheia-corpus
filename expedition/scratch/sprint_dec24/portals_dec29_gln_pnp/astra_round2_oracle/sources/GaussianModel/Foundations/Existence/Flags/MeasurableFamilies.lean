import GaussianModel.Foundations.Existence.Flags.Basic

noncomputable section
namespace GaussianFoundations.Existence.Flags
open _root_.GaussianFoundations.Flag Galois MeasureTheory Set Filter Topology
variable {α : Type*} [Lattice α] [BoundedOrder α] [RankLattice α] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {a b c s t ε : ℝ}

theorem sub_mul_exc_le_dist₂ (y z : Flag α) (l : s ≤ t) : (t - s) * exc (y t) (z s) ≤ dist y z := by
  have i := y.integrates_dist z
  rw [← i.eq, mul_comm, ← Real.volume_real_Icc_of_le l]
  exact (setIntegral_ge_of_const_le_real measurableSet_Icc (by simp) (fun r m => (excess_mono₃ (y.antitone m.2) (z.antitone m.1)).trans (excess_le_dist₂ ..))
    i.integrable.integrableOn).trans (setIntegral_le_integral i.integrable (.of_forall fun _ => dist_nonneg))

theorem exists_step_near (y : Flag α) (t : ℝ) (p : 0 < ε) : ∃ s : ℚ, s < t ∧ ∀ᶠ z in 𝓝 y, dist (y t) (z s) < ε := by
  obtain ⟨r, d, l⟩ := (((y.tendsto_lt t).eventually (Metric.ball_mem_nhds _ p)).and self_mem_nhdsWithin).exists
  obtain ⟨s, l, l'⟩ := exists_rat_btwn (show r < t from l)
  refine ⟨s, l', (ContinuousAt.eventually_lt (f := fun z => dist y z / (t - s) + (dist z y / (s - r) + dist (y r) (y t))) (by fun_prop) continuousAt_const
    (by simpa using d)).mono fun z => lt_of_le_of_lt ?_⟩
  exact add_le_add ((le_div_iff₀' (sub_pos.2 l')).2 (sub_mul_exc_le_dist₂ y z l'.le))
    ((excess_triangle₄ _ (y r) _).trans (add_le_add ((le_div_iff₀' (sub_pos.2 l)).2 (sub_mul_exc_le_dist₂ z y l.le)) (excess_le_dist₂ ..)))

theorem isClosed_in {P : α → Prop} (c : IsClosed {X | P X}) : IsClosed {y : Flag α | y.In P} := isClosed_iff_frequently.2 fun y f t =>
  c.closure_subset <| Metric.mem_closure_iff.2 fun _ p =>
    let ⟨s, _, e⟩ := exists_step_near y t p; let ⟨_, m, d⟩ := (f.and_eventually e).exists; ⟨_, m s, d⟩

theorem stronglyMeasurable_of_dist {X : Type*} [MetricSpace X] {f : Ω → X} (s : TopologicalSpace.IsSeparable (range f)) (m : ∀ x, Measurable fun ω => dist (f ω) x) :
    StronglyMeasurable f := by
  borelize X
  refine stronglyMeasurable_iff_measurable_separable.2 ⟨measurable_of_isClosed fun F c => ?_, s⟩
  obtain ⟨D, l, n, d⟩ := (s.mono (inter_subset_right (s := F))).exists_countable_dense_subset
  have := n.to_subtype
  rw [show f ⁻¹' F = {ω | f ω ∈ closure (range ((↑) : D → X))} from Set.ext fun ω => by
    rw [Subtype.range_coe]; exact ⟨fun h => d ⟨h, ω, rfl⟩, fun h => closure_minimal (l.trans inter_subset_left) c h⟩]
  simp only [Metric.mem_closure_range_iff_nat]
  exact measurableSet_setOfPred.2 (.forall fun n => .exists fun x => measurableSet_setOfPred.1 (measurableSet_lt (m x) measurable_const))

theorem measurable_step {y : Ω → Flag α} (m : StronglyMeasurable y) (t : ℝ) : StronglyMeasurable (y · t) := by
  borelize (Flag α)
  have k (f : α → α) (mono : Monotone f) (d : ∀ A B, dist (f A) (f B) ≤ dist A B) : Measurable fun ω => rk (f (y ω t)) :=
    (UpperSemicontinuous.measurable (f := fun z : Flag α => rk (f (z t))) fun z c (l : _ < c) =>
      let ⟨s, l, e⟩ := exists_step_near z t (sub_pos.2 l)
      e.mono fun w e => show rk (f (w t)) < c by linarith [rk_mono (mono (w.antitone l.le)), d (z t) (w s), (abs_le.1 (abs_rk_sub_le (f (z t)) (f (w s)))).1]).comp m.measurable
  refine stronglyMeasurable_of_dist ?_ fun A => ?_
  · obtain ⟨D, n, d⟩ := m.isSeparable_range
    refine ⟨_, n.image2 countable_univ fun z (s : ℚ) => z s, range_subset_iff.2 fun ω => Metric.mem_closure_iff.2 fun _ p => ?_⟩
    obtain ⟨s, _, e⟩ := exists_step_near (y ω) t p
    obtain ⟨z, m, d⟩ := ((mem_closure_iff_frequently.1 (d ⟨ω, rfl⟩)).and_eventually e).exists
    exact ⟨_, ⟨z, m, s, trivial, rfl⟩, d⟩
  · simp only [dist_eq_rk]
    exact (k (· ⊔ A) (fun _ _ l => sup_le_sup_right l A) fun X Y => by simpa using dist_sup_sup X A Y A).sub
      (k (· ⊓ A) (fun _ _ => inf_le_inf_right A) fun X Y => by simpa using dist_inf_inf X A Y A)

theorem measurable_of_left {f : Ω → ℝ → ℝ} (m : ∀ t, Measurable (f · t)) (l : ∀ ω t, Tendsto (f ω) (𝓝[≤] t) (𝓝 (f ω t))) : Measurable f.uncurry := by
  refine measurable_of_tendsto_metrizable (f := fun (n : ℕ) (p : Ω × ℝ) => f p.1 (⌊p.2 * (n + 1)⌋ / (n + 1))) (fun n => ?_) (tendsto_pi_nhds.2 fun p => (l p.1 p.2).comp ?_)
  · exact (measurable_from_prod_countable_left (f := fun p : Ω × ℤ => f p.1 (p.2 / (n + 1))) fun k => m (k / (n + 1))).comp (f := fun p : Ω × ℝ => (p.1, ⌊p.2 * (n + 1)⌋)) (by fun_prop)
  have le (n : ℕ) : ⌊p.2 * (n + 1)⌋ / (n + 1) ≤ p.2 := (div_le_iff₀ (by positivity)).2 (Int.floor_le _)
  refine tendsto_nhdsWithin_iff.2 ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => p.2 - 1 / (n + 1))
    (by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub p.2) tendsto_const_nhds (fun n => ?_) le, .of_forall le⟩
  dsimp only; grw [← Int.sub_one_lt_floor]; apply le_of_eq; field_simp

theorem step_outside {y : Flag α} (h : y.LawSupportedIn (Icc a b)) (l : max |a| |b| < |t|) : y t = (0 : Flag α) t := by
  rw [Flag.zero_apply]; split_ifs
  exacts [const_le_iff.1 ((const_mono (by grind)).trans (lawSupportedIn_Icc_iff₃.1 h).1), (lawSupportedIn_Icc_iff.1 h).2 t (by grind)]

theorem abs_meanOn_le_rk {y : Flag α} (h : y.LawSupportedIn (Icc a b)) (A) : |y.meanOn A| ≤ max |a| |b| * rk A := by
  have m := Nullstellensatz.supermodular_meanOn (a := -max |a| |b|) (b := max |a| |b|) (h.mono (by grind))
  exact abs_le.2 ⟨by simpa using m.ge (bot_le (a := A)), by simpa using m.le (bot_le (a := A))⟩

theorem dist_le_width {y z : Flag α} (h : y.LawSupportedIn (Icc a b)) (k : z.LawSupportedIn (Icc a b)) : dist y z ≤ rk (⊤ : α) * (b - a) := by
  rw [lawSupportedIn_Icc_iff₃] at *; simpa [mul_sub] using dist_le_of_between h.1 k.1 h.2 k.2

variable [IsFiniteMeasure μ]

theorem integrates_integral {f : Ω → ℝ → ℝ} {v : Ω → ℝ} (h : ∀ ω, Integrates (f ω) (v ω)) (m : ∀ t, Measurable (f · t)) (l : ∀ ω t, Tendsto (f ω) (𝓝[≤] t) (𝓝 (f ω t)))
    (C R : ℝ) (b : ∀ ω t, |f ω t| ≤ C) (z : ∀ ω t, R < |t| → f ω t = 0) : Measurable v ∧ Integrates (fun t => ∫ ω, f ω t ∂μ) (∫ ω, v ω ∂μ) := by
  have m := measurable_of_left m l
  have i : Integrable f.uncurry (μ.prod volume) := by
    refine ((integrable_const C).mul_prod ((integrableOn_const (C := (1 : ℝ)) (s := Icc (-R) R) (by simp)).integrable_indicator measurableSet_Icc)).mono'
      m.aestronglyMeasurable (.of_forall fun ⟨ω, t⟩ => ?_)
    by_cases k : t ∈ Icc (-R) R; exacts [by simpa [k] using b ω t, by simpa [k] using z ω t (by grind)]
  obtain rfl := funext fun ω => (h ω).eq
  exact ⟨m.stronglyMeasurable.integral_prod_right.measurable, i.integral_prod_right, (integral_integral_swap i).symm⟩

theorem integrates_integral_pair {y z : Ω → Flag α} {a' b'} (h : ∀ ω, (y ω).LawSupportedIn (Icc a b)) (k : ∀ ω, (z ω).LawSupportedIn (Icc a' b'))
    (m : ∀ t, Measurable fun ω => (y ω).meanOn (z ω t)) :
    Integrates (fun t => ∫ ω, (y ω).meanOn (z ω t) ∂μ - if t ≤ 0 then ∫ ω, (y ω).mean ∂μ else 0) (∫ ω, pair (y ω) (z ω) ∂μ) := by
  have e (y : Flag α) (t : ℝ) : (if t ≤ 0 then y.mean else 0) = y.meanOn ((0 : Flag α) t) := by simp [Flag.zero_apply, apply_ite y.meanOn]
  have n t : Measurable fun ω => (y ω).meanOn ((0 : Flag α) t) := by
    simp only [← e]; split_ifs; exacts [by simpa [(lawSupportedIn_Icc_iff.1 (k _)).1] using m a', by simp]
  have B ω A : |(y ω).meanOn A| ≤ max |a| |b| * rk (⊤ : α) := by grw [abs_meanOn_le_rk (h ω), rk_le_top A]
  refine (integrates_integral (μ := μ) (f := fun ω t => (y ω).meanOn (z ω t) - (y ω).meanOn ((0 : Flag α) t)) (fun ω => by simpa only [e] using (y ω).integrates_pair (z ω))
    (fun t => (m t).sub (n t)) (fun ω t => (((y ω).continuous_meanOn.tendsto _).comp (tendsto_left ..)).sub (((y ω).continuous_meanOn.tendsto _).comp (tendsto_left ..))) _ (max |a'| |b'|)
    (fun ω t => (abs_sub ..).trans (add_le_add (B ..) (B ..))) fun ω t l => by rw [step_outside (k ω) l, sub_self]).2.congr (fun t => ?_) rfl
  rw [integral_sub (.of_bound (m t).aestronglyMeasurable _ (.of_forall fun _ => B ..)) (.of_bound (n t).aestronglyMeasurable _ (.of_forall fun _ => B ..))]
  simp only [← e]; split_ifs <;> simp

end GaussianFoundations.Existence.Flags
