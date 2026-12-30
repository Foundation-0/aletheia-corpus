import GaussianModel.Foundations.CodesAndCurves.Divisors.Defs
import GaussianModel.Foundations.CodesAndCurves.Divisors.ApproximatingLattices
import GaussianModel.Foundations.Integers.LocalDistance

noncomputable section
namespace GaussianFoundations.Probe
open Filter Topology MeasureTheory Sheaf Places Parts Integers Set
variable {L : Lin} [World L] [Sheaves L] [Places L] {ι : Type} [Finite ι] {E E' : Set L.Place} {V : L.Div} {f g : L.Place → ℝ}

theorem visible_le : visible L ≤ MeasureSpace.toMeasurableSpace := MeasurableSpace.generateFrom_le fun _ h => h.1

theorem Visible.measurableSet (h : Visible E) : MeasurableSet E := visible_le _ h

theorem Visible.of_ae (h : Visible E) (m : MeasurableSet E') (e : ∀ᵐ v, v ∈ E ↔ v ∈ E') : Visible E' := by
  have : Visible (symmDiff E E') := .basic _ ⟨h.measurableSet.symmDiff m, Unit, inferInstance, ⊤, 0, 0, le_rfl, e.mono (by simp +contextual [mem_symmDiff])⟩
  simpa using h.symmDiff this

theorem visible_of_ae (h : Measurable[visible L] f) (m : Measurable g) (e : ∀ᵐ v, f v = g v) : Measurable[visible L] g :=
  fun _ s => Visible.of_ae (h s) (m s) (e.mono (by simp +contextual))

theorem visible_tail (F : L.Sheaf ι) (p : 0 ≤ V) (c : ℝ) : Measurable[visible L] fun v => tail F v (c * order V v) := by
  refine visible_of_ae (f := fun v => tail F v (order (max c 0 • V) v)) (measurable_of_Ioi fun t => .basic _
    ⟨measurable_id.tail (measurable_order _) measurableSet_Ioi, ι, ‹_›, F, _, t, smul_div_nonneg (le_max_right c 0) p, by simp⟩)
    (measurable_id.tail ((measurable_order V).const_mul c)) ((order_smul p (le_max_right c 0)).mono fun v e => ?_)
  simp [e, tail, max_mul_of_nonneg _ _ (order_nonneg V v)]

private theorem measurable_mean {α : Type} {_ : MeasurableSpace α} {F : L.Sheaf ι} {v : α → L.Place} {a : α → ℝ} (p : ∀ x, 0 ≤ a x)
    (h : ∀ t, Measurable fun x => tail F (v x) (t * a x)) (c : ℝ) : Measurable fun x => ∫ t in Ioc 0 1, c - tail F (v x) (t * a x) := by
  suffices Measurable fun x : α × ℝ => tail F (v x.1) (x.2 * a x.1) from (this.const_sub c).stronglyMeasurable.integral_prod_right'.measurable
  refine measurable_of_Ioi fun s => ?_
  convert MeasurableSet.iUnion fun r : ℚ => (h r (measurableSet_Ioi (a := s))).prod (measurableSet_Iio (a := (r : ℝ)))
  ext ⟨x, t⟩
  simp only [mem_preimage, mem_Ioi, mem_iUnion, mem_prod, mem_Iio]
  refine ⟨fun l => ?_, fun ⟨r, l, k⟩ => l.trans_le (antitone_tail _ _ (mul_le_mul_of_nonneg_right k.le (p x)))⟩
  obtain ⟨b, k, l⟩ := exists_lt_tail l
  obtain ⟨ε, e, small⟩ := exists_pos_mul_lt (sub_pos.2 k) (a x)
  obtain ⟨r, i, j⟩ := exists_rat_btwn (lt_add_of_pos_right t e)
  exact ⟨r, l.trans_le (antitone_tail _ _ (by nlinarith [p x])), i⟩

theorem visible_locDist (p : 0 ≤ V) {c : ℝ} (q : 0 ≤ c) (X Y : L.Sub ι) : Measurable[visible L] fun v => locDist v (c * order V v) X Y := by
  obtain ⟨B, b, s⟩ := exists_subbundle_seq_tendsto X
  obtain ⟨C, d, t⟩ := exists_subbundle_seq_tendsto Y
  have lim (v : L.Place) := ((continuous_locDist v (c * order V v) continuous_fst continuous_snd).tendsto (X, Y)).comp (s.prodMk_nhds t)
  simp only [Function.comp_def] at lim
  refine @measurable_of_tendsto_metrizable _ _ (visible L) _ _ _ _ (fun n v => locDist v (c * order V v) (B n) (C n)) _ (fun n => ?_)
    (tendsto_pi_nhds.2 lim)
  simp only [locDist_eq, locRk, sumRk_eq _ _ (b n) (d n), intervalIntegral.integral_of_le zero_le_one]
  exact (((measurable_mean (fun v => mul_nonneg q (order_nonneg V v))
    (fun t => by simpa only [mul_assoc] using visible_tail _ p (t * c)) _).const_mul _).sub_const _).sub_const _

theorem visible_dist_val (X Y : L.Sub ι) : Measurable[visible L] fun v => dist (val v X) (val v Y) :=
  visible_of_ae (visible_locDist (le_refl 0) le_rfl X Y) (continuous_dist_val X Y).measurable <|
    (ae_tailOf_zero (.fst + .snd) (X.prod Y)).mono fun v e => by simp [locDist, e, dist_eq_two_mul_excess, exc, Lin.Sub.sup_eq_map]; ring

theorem good_support (h : Good f) (k : Good g) (p : ∀ v, 0 ≤ g v) : Good ({v | 0 < f v}.indicator g) := by
  have (m : ℕ) : Good (m • f) := by induction m with | zero => simpa using .zero | succ m ih => exact succ_nsmul f m ▸ ih.add h
  refine .of_dominated (fun m => ((this m).sup .zero).inf k) k.integrable (fun m v => by simp; grind) fun v => tendsto_const_nhds.congr' ?_
  obtain l | l := lt_or_ge 0 (f v)
  · exact ((tendsto_natCast_atTop_atTop.atTop_mul_const l).eventually_ge_atTop (g v)).mono fun m e => by simp [l, e]
  · exact .of_forall fun m => by simp [l, mul_nonpos_of_nonneg_of_nonpos m.cast_nonneg l, p]

theorem good_iUnion {E : ℕ → Set L.Place} (h : ∀ n, Good ((E n).indicator (order V))) : Good ((⋃ n, E n).indicator (order V)) := by
  classical
  refine .of_dominated (U := fun m => (accumulate E m).indicator (order V)) (fun m => ?_) (integrable_order V).abs
    (fun m v => norm_indicator_le_norm_self (order V) v) fun v => ?_
  · induction m with
    | zero => simpa using h 0
    | succ m ih => exact (ih.sup (h (m + 1))).congr (.of_forall fun v => by
        have := order_nonneg V v; simp only [accumulate_succ, Pi.sup_apply, indicator_apply, mem_union]; grind)
  · rw [← iUnion_accumulate]; exact (monotone_accumulate.tendsto_indicator _ _ v).mono_right (pure_le_nhds _)

theorem Visible.good (h : Visible E) (p : 0 ≤ V) : Good (E.indicator (order V)) := by
  classical
  induction h with
  | empty => exact Good.zero.congr (by simp)
  | compl E _ h => rw [indicator_compl]; exact (Good.order p).sub h
  | iUnion E _ h => exact good_iUnion h
  | basic E h =>
    obtain ⟨-, ι, _, F, U, t, q, e⟩ := h
    obtain l | l := lt_or_ge t (sheafCorank F)
    · exact (Good.order p).congr (e.mono fun v e => by simp [e, l.trans_le (corank_le_tail ..)])
    obtain _ | _ := isEmpty_or_nonempty ι
    · have (v : L.Place) (a : ℝ) : tail F v a ≤ t := (tail_le_card ..).trans (by simpa using (sheafCorank_nonneg F).trans l)
      exact Good.zero.congr (e.mono fun v e => by simp [e, this])
    obtain ⟨s, -, k, lim⟩ := exists_seq_strictAnti_tendsto t
    refine (good_iUnion fun n => good_support ((Good.quantile (l.trans_lt (k n)) (add_nonneg q p)).sub (.order q)) (.order p) (order_nonneg V)).congr ?_
    filter_upwards [e, ae_lt_quantile_iff F, order_add q p] with v e iff add
    obtain z | z := (order_nonneg V v).eq_or_lt
    · simp [indicator_apply, ← z]
    have : (∃ n, s n < tail F v (order U v)) ↔ v ∈ E := ⟨fun ⟨n, h⟩ => e.2 ((k n).trans h), fun h => (lim.eventually_lt_const (e.1 h)).exists⟩
    simp [indicator_apply, add, z, iff _ (l.trans_lt (k _)) _ (order_nonneg U v), this]

end GaussianFoundations.Probe
