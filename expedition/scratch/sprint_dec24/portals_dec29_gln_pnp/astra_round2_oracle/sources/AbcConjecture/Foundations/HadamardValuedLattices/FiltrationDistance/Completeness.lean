module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationDistance.TriangleInequality

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped ENNReal
noncomputable section
namespace AbcFoundations.FilDistance
open ValLat Fil
variable {L : Type*} [RkLat L]

theorem lintegral_le_of_tendsto {μ : Measure ℝ} {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {C : ℝ≥0∞} (hf : ∀ n, Measurable (f n))
    (lim : ∀ᵐ a ∂μ, Tendsto (fun n => f n a) atTop (𝓝 (g a)))
    (bd : ∀ᶠ n in atTop, ∫⁻ a, ENNReal.ofReal (f n a) ∂μ ≤ C) : ∫⁻ a, ENNReal.ofReal (g a) ∂μ ≤ C :=
  calc ∫⁻ a, ENNReal.ofReal (g a) ∂μ = ∫⁻ a, liminf (fun n => ENNReal.ofReal (f n a)) atTop ∂μ :=
        lintegral_congr_ae (lim.mono fun _ ha => (ENNReal.tendsto_ofReal ha).liminf_eq.symm)
    _ ≤ liminf (fun n => ∫⁻ a, ENNReal.ofReal (f n a) ∂μ) atTop := lintegral_liminf_le fun n => (hf n).ennreal_ofReal
    _ ≤ C := liminf_le_of_frequently_le' bd.frequently

theorem lintegral_d1_le (x y : Fil L) :
    ∫⁻ a, ENNReal.ofReal (d1 (x.step a) (y.step a)) ≤ ENNReal.ofReal (√(mass L) * filtrationDist x y) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_d1 x y) (.of_forall fun a => d1_nonneg _ _)]
  exact ENNReal.ofReal_le_ofReal (integral_d1_le x y)

theorem ae_summable_d1 {x y : ℕ → Fil L} (h : Summable fun n => filtrationDist (x n) (y n)) :
    ∀ᵐ a, Summable fun n => d1 ((x n).step a) ((y n).step a) := by
  have meas : ∀ n, Measurable fun a => ENNReal.ofReal (d1 ((x n).step a) ((y n).step a)) := fun n =>
    (measurable_d1 _ _).ennreal_ofReal
  have fin : ∫⁻ a, ∑' n, ENNReal.ofReal (d1 ((x n).step a) ((y n).step a)) ≠ ∞ := by
    rw [lintegral_tsum fun n => (meas n).aemeasurable]
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum fun n => lintegral_d1_le (x n) (y n))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (Real.sqrt_nonneg _) (filtrationDist_nonneg _ _)) (h.mul_left _)]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_lt_top (Measurable.tsum meas) fin] with a ha
  simpa only [ENNReal.toReal_ofReal (d1_nonneg _ _)] using ENNReal.summable_toReal ha.ne

theorem exists_subseq_step {x : ℕ → Fil L} {y : Fil L} (h : Tendsto (fun n => filtrationDist (x n) y) atTop (𝓝 0)) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ a, Tendsto (fun n => d1 ((x (k n)).step a) (y.step a)) atTop (𝓝 0) := by
  obtain ⟨k, mono, hk⟩ := extraction_forall_of_eventually
    fun n : ℕ => h.eventually_lt_const (show (0 : ℝ) < (1 / 2) ^ n by positivity)
  have sum : Summable fun n => filtrationDist (x (k n)) y :=
    .of_nonneg_of_le (fun n => filtrationDist_nonneg _ _) (fun n => (hk n).le) summable_geometric_two
  exact ⟨k, mono, (ae_summable_d1 (y := fun _ => y) sum).mono fun a ha => ha.tendsto_atTop_zero⟩

theorem exists_lim_of_summable {s : ℕ → L} (h : Summable fun n => d1 (s n) (s (n + 1))) :
    ∃ b, Tendsto (fun n => d1 (s n) b) atTop (𝓝 0) := by
  let := ValLat.metric (L := L)
  have cauchy : CauchySeq s := cauchySeq_of_summable_dist h
  exact exists_lim s (Metric.cauchySeq_iff.1 cauchy)

theorem exists_limit_steps {u : ℕ → Fil L} (h : ∀ᵐ a, ∃ s, Tendsto (fun n => d1 ((u n).step a) s) atTop (𝓝 0)) :
    ∃ y : ℝ → L, Antitone y ∧ (∀ a, y a = ⨅ b ∈ Iio a, y b) ∧
      ∀ᵐ a, Tendsto (fun n => d1 ((u n).step a) (y a)) atTop (𝓝 0) := by
  let D := {a | ∃ s, Tendsto (fun n => d1 ((u n).step a) s) atTop (𝓝 0)}
  choose! s hs using fun a (ha : a ∈ D) => ha
  let y : ℝ → L := fun a => ⨅ b ∈ D ∩ Iio a, s b
  have anti : Antitone y := fun a a' h => biInf_mono fun b hb => ⟨hb.1, lt_of_lt_of_le hb.2 h⟩
  have below : ∀ b ∈ D, ∀ a > b, y a ≤ s b := fun b hb a ha => iInf₂_le b ⟨hb, ha⟩
  have above : ∀ a ∈ D, s a ≤ y a := fun a ha => le_iInf₂ fun b hb =>
    le_of_tendsto_d1 (hs a ha) (hs b hb.1) (.of_forall fun n => (u n).anti (le_of_lt hb.2))
  refine ⟨y, anti, fun a => le_antisymm (le_iInf₂ fun b hb => anti (le_of_lt hb)) (le_iInf₂ fun b hb => ?_), ?_⟩
  · obtain ⟨c, hc, hc'⟩ := exists_between (show b < a from hb.2)
    exact (iInf₂_le c hc').trans (below b hb.1 c hc)
  · have antiv : Antitone fun a => val (y a) := fun a b h => ValLat.val_mono (anti h)
    filter_upwards [h, antiv.countable_not_continuousAt.ae_notMem volume] with a ha cont
    have lim : Tendsto (fun b => val (y b)) (𝓝[>] a) (𝓝 (val (y a))) :=
      (not_not.1 cont : ContinuousAt _ a).continuousWithinAt.tendsto
    have le : val (y a) ≤ val (s a) := le_of_tendsto lim <| by
      filter_upwards [self_mem_nhdsWithin] with b hb using ValLat.val_mono (below a ha b hb)
    exact eq_of_le_of_val_le (above a ha) le ▸ hs a ha

theorem lintegral_tail (x : Fil L) : ∫⁻ t in Ioi (0:ℝ), x.law {s | t ≤ |s|} * ENNReal.ofReal t ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.law) := by
  rw [← lintegral_comp_eq_lintegral_meas_le_mul x.law (f := fun s => |s|) (g := fun t => t)
    (.of_forall fun s => abs_nonneg s) (by fun_prop) (fun t _ => by simp)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => le_of_lt ht),
    ofReal_integral_eq_lintegral_ofReal (memLp_law x).integrable_sq (.of_forall fun s => sq_nonneg s)]
  refine lintegral_mono fun s => ENNReal.ofReal_le_ofReal ?_
  rw [integral_id, sq_abs]
  nlinarith [sq_nonneg s]

theorem lintegral_pos_le (x : Fil L) : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * val (x.step t)) ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.law) := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) (lintegral_tail x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), ← law_Ici, ofReal_measureReal, mul_comm]
  exact mul_le_mul_left (measure_mono fun s hs => le_trans hs (le_abs_self s)) _

theorem lintegral_neg_le (x : Fil L) : ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * (mass L - val (x.step (-t)))) ≤
    ENNReal.ofReal (∫ s, s ^ 2 ∂x.law) := by
  refine le_trans (setLIntegral_mono' measurableSet_Ioi fun t ht => ?_) (lintegral_tail x)
  rw [ENNReal.ofReal_mul (le_of_lt ht), ← law_Iio, ofReal_measureReal, mul_comm]
  exact mul_le_mul_left (measure_mono fun s hs => le_trans (lt_neg.1 hs).le (neg_le_abs s)) _

theorem tendsto_val {s : ℕ → L} {b : L} (h : Tendsto (fun n => d1 (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => val (s n)) atTop (𝓝 (val b)) :=
  tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun _ => abs_val_sub_le _ _) h)

theorem eq_zero_of_integrableOn {g : ℝ → ℝ} {c : ℝ} (int : IntegrableOn (fun t => t * g t) (Ioi 0)) (hc : 0 ≤ c)
    (h : ∀ t, c ≤ g t) : c = 0 := by
  have : IntegrableOn (fun _ : ℝ => c) (Ioi 1) :=
    (int.mono_set (Ioi_subset_Ioi zero_le_one)).mono' aestronglyMeasurable_const
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
        rw [Real.norm_eq_abs, abs_of_nonneg hc]; nlinarith [h t, mem_Ioi.1 ht])
  simpa using (integrableOn_const_iff).1 this

theorem isFil_of_ae_lim {u : ℕ → Fil L} {y : ℝ → L} {B : ℝ} (anti : Antitone y) (left : ∀ a, y a = ⨅ b ∈ Iio a, y b)
    (lim : ∀ᵐ a, Tendsto (fun n => d1 ((u n).step a) (y a)) atTop (𝓝 0)) (bd : ∀ n, ∫ s, s ^ 2 ∂(u n).law ≤ B) :
    IsFil y := by
  have meas : ∀ {y : ℝ → L}, Antitone y → Measurable fun a => val (y a) := fun anti =>
    Antitone.measurable fun a b h => ValLat.val_mono (anti h)
  have finite : ∀ {g : ℝ → ℝ}, Measurable g → (∀ t, 0 ≤ g t) →
      ∫⁻ t in Ioi (0:ℝ), ENNReal.ofReal (t * g t) ≤ ENNReal.ofReal B → IntegrableOn (fun t => t * g t) (Ioi 0) :=
    fun mg g₀ le => ⟨(measurable_id'.mul mg).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => mul_nonneg (le_of_lt ht) (g₀ t))).2
        (le.trans_lt ENNReal.ofReal_lt_top)⟩
  have pos : IntegrableOn (fun t => t * val (y t)) (Ioi 0) :=
    finite (meas anti) (fun _ => RkLat.val_nonneg _) <| lintegral_le_of_tendsto
      (fun n => measurable_id'.mul (meas (u n).anti))
      (ae_restrict_of_ae (lim.mono fun t ht => (tendsto_val ht).const_mul t))
      (.of_forall fun n => (lintegral_pos_le (u n)).trans (ENNReal.ofReal_le_ofReal (bd n)))
  have neg : IntegrableOn (fun t => t * (mass L - val (y (-t)))) (Ioi 0) :=
    finite (((meas anti).comp measurable_neg).const_sub _) (fun _ => sub_nonneg.2 (RkLat.val_le_mass _)) <|
      lintegral_le_of_tendsto (fun n => measurable_id'.mul (((meas (u n).anti).comp measurable_neg).const_sub _))
        (ae_restrict_of_ae (((Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae lim).mono
          fun t ht => ((tendsto_val ht).const_sub _).const_mul t))
        (.of_forall fun n => (lintegral_neg_le (u n)).trans (ENNReal.ofReal_le_ofReal (bd n)))
  refine ⟨anti, left, RkLat.eq_top_of_val (sub_nonpos.1 (le_of_eq ?_)), RkLat.eq_bot_of_val (le_of_eq ?_), pos, ?_⟩
  · exact eq_zero_of_integrableOn neg (sub_nonneg.2 (RkLat.val_le_mass _))
      fun t => sub_le_sub_left (ValLat.val_mono (le_iSup y _)) _
  · exact eq_zero_of_integrableOn pos (RkLat.val_nonneg _) fun t => ValLat.val_mono (iInf_le y t)
  · rw [← neg_zero] at neg
    simpa using neg.comp_neg_Iio.neg

theorem sq_law_le (x y : Fil L) : ∫ s, s ^ 2 ∂x.law ≤ 2 * filtrationDist x y ^ 2 + 2 * ∫ s, s ^ 2 ∂y.law := by
  have i₁ := (memLp_sub x y).integrable_sq.const_mul 2
  have i₂ := (memLp_snd x y).integrable_sq.const_mul 2
  rw [← map_fst_jointLaw x y, ← map_snd_jointLaw x y, integral_map (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop), filtrationDist_sq, ← integral_const_mul, ← integral_const_mul,
    ← integral_add i₁ i₂]
  refine integral_mono (memLp_fst x y).integrable_sq (i₁.add i₂) fun p => ?_
  dsimp only
  nlinarith [sq_nonneg (p.1 - 2 * p.2)]

theorem ell_add_ell_le (x y v : Fil L) (r : ℝ) :
    ell x y r + ell y x r ≤ ell x v r + ell v x r + ∫ a, d1 (v.step a) (y.step a) := by
  have h₁ := ell_triangle x v y r 0
  have h₂ := ell_triangle y v x 0 r
  have h₃ := integral_add (integrable_rel v y 0) (integrable_rel y v 0)
  simp only [add_zero, zero_add, sub_zero, ← d1_eq, ell] at *
  linarith

theorem lintegral_ell_add (x y : Fil L) :
    ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal (ell x y r + ell y x r) = ENNReal.ofReal (filtrationDist x y ^ 2 / 2) := by
  have int : IntegrableOn (fun r => ell x y r + ell y x r) (Ioi 0) := (integrableOn_ell x y).add (integrableOn_ell y x)
  rw [← ofReal_integral_eq_lintegral_ofReal int (.of_forall fun r => add_nonneg (ell_nonneg _ _ _) (ell_nonneg _ _ _)),
    filtrationDist_sq_eq_ell, integral_add (integrableOn_ell x y) (integrableOn_ell y x), mul_div_cancel_left₀ _ two_ne_zero]

theorem filtrationDist_le_of_tendsto {x y : Fil L} {v : ℕ → Fil L} {C : ℝ} (hC : 0 ≤ C)
    (lim : Tendsto (fun n => ∫ a, d1 ((v n).step a) (y.step a)) atTop (𝓝 0))
    (bd : ∀ᶠ n in atTop, filtrationDist x (v n) ≤ C) : filtrationDist x y ≤ C := by
  have conv : ∀ r, Tendsto (fun n => ell x (v n) r + ell (v n) x r) atTop (𝓝 (ell x y r + ell y x r)) := fun r => by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) lim)
    have h₁ := ell_add_ell_le x y (v n) r
    have h₂ := ell_add_ell_le x (v n) y r
    simp only [d1_comm (y.step _)] at h₂
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have fatou := lintegral_le_of_tendsto (μ := volume.restrict (Ioi 0)) (C := ENNReal.ofReal (C ^ 2 / 2))
    (fun n => (antitone_ell x (v n)).measurable.fun_add (antitone_ell (v n) x).measurable) (.of_forall conv)
    (bd.mono fun n hn => by
      rw [lintegral_ell_add]
      exact ENNReal.ofReal_le_ofReal (by gcongr; exact filtrationDist_nonneg _ _))
  rw [lintegral_ell_add, ENNReal.ofReal_le_ofReal_iff (by positivity)] at fatou
  exact (abs_le_of_sq_le_sq' (by linarith) hC).2

theorem tendsto_d1 (p : L) {s : ℕ → L} {b : L} (h : Tendsto (fun n => d1 (s n) b) atTop (𝓝 0)) :
    Tendsto (fun n => d1 p (s n)) atTop (𝓝 (d1 p b)) := by
  refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h)
  have h₁ := d1_triangle p (s n) b
  have h₂ := d1_triangle p b (s n)
  rw [d1_comm b] at h₂
  rw [Real.dist_eq, abs_le]
  constructor <;> linarith

theorem exists_lim_fil (u : ℕ → Fil L) (h : ∀ N n m, N ≤ n → N ≤ m → filtrationDist (u n) (u m) < (1 / 2) ^ N) :
    ∃ y, Tendsto (fun n => filtrationDist (u n) y) atTop (𝓝 0) := by
  have sum : Summable fun n => filtrationDist (u n) (u (n + 1)) :=
    .of_nonneg_of_le (fun n => filtrationDist_nonneg _ _) (fun n => (h n _ _ le_rfl n.le_succ).le) summable_geometric_two
  obtain ⟨s, anti, left, lim⟩ := exists_limit_steps ((ae_summable_d1 sum).mono fun a => exists_lim_of_summable)
  have bd : ∀ n, ∫ s, s ^ 2 ∂(u n).law ≤ 2 * 1 ^ 2 + 2 * ∫ s, s ^ 2 ∂(u 0).law := fun n => by
    refine (sq_law_le (u n) (u 0)).trans ?_
    gcongr
    exacts [filtrationDist_nonneg _ _, by simpa using (h 0 n 0 n.zero_le le_rfl).le]
  let y : Fil L := .of s (isFil_of_ae_lim anti left lim bd)
  have near : ∀ n, ∀ᶠ m in atTop, filtrationDist (u n) (u m) ≤ (1 / 2) ^ n := fun n =>
    (eventually_ge_atTop n).mono fun m hm => (h n n m le_rfl hm).le
  have geo : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := summable_geometric_two.tendsto_atTop_zero
  have one : ∀ n, ∫ a, d1 ((u n).step a) (y.step a) ≤ √(mass L) * (1 / 2) ^ n := fun n => by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),
      ofReal_integral_eq_lintegral_ofReal (integrable_d1 _ y) (.of_forall fun a => d1_nonneg _ _)]
    refine lintegral_le_of_tendsto (fun m => measurable_d1 (u n) (u m)) (lim.mono fun a => tendsto_d1 _)
      ((near n).mono fun m hm => (lintegral_d1_le _ _).trans (ENNReal.ofReal_le_ofReal (by gcongr)))
  have l1 : Tendsto (fun n => ∫ a, d1 ((u n).step a) (y.step a)) atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg fun a => d1_nonneg _ _) one (by simpa using geo.const_mul √(mass L))
  exact ⟨y, squeeze_zero (fun n => filtrationDist_nonneg _ _) (fun n => filtrationDist_le_of_tendsto (by positivity) l1 (near n)) geo⟩

end AbcFoundations.FilDistance
