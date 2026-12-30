module

public import AbcConjecture.Foundations.HadamardValuedLattices.HarderNarasimhanExistence.MaximizerChain
public import AbcConjecture.Foundations.HadamardValuedLattices.HarderNarasimhanExistence.ChoquetIntegral
public import AbcConjecture.Foundations.Preliminaries.Filtrations.RiemannSums
public import AbcConjecture.Foundations.Preliminaries.Filtrations.MeanIntegral
public import AbcConjecture.Foundations.Preliminaries.Real.Increments

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace HNExistence
open HCone Fil
variable {L : Type*} [RkLat L] {P : Sublattice L} {d : L → ℝ}

theorem sub_le_integral_of_increments {V r : ℝ → ℝ} (anti : Antitone r) {a c : ℝ} (hac : a ≤ c)
    (h : ∀ x y, x ≤ y → V y - V x ≤ (y - x) * r x) : V c - V a ≤ ∫ b in a..c, r b := by
  have step : ∀ δ, 0 ≤ δ → ∀ n : ℕ,
      V (a + n * δ) - V a - ∫ b in a..(a + n * δ), r b ≤ δ * (r a - r (a + n * δ)) := fun δ hδ n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have hy : a + n * δ ≤ a + n * δ + δ := le_add_of_nonneg_right hδ
      have h₁ := h _ _ hy
      have h₂ := integral_mem_of_antitone anti hy
      rw [Nat.cast_succ, add_one_mul, ← add_assoc, ← intervalIntegral.integral_add_adjacent_intervals
        (b := a + n * δ) anti.intervalIntegrable anti.intervalIntegrable]
      rw [add_sub_cancel_left] at h₁ h₂
      linarith [h₂.1]
  have lim : Tendsto (fun n : ℕ => (c - a) / n * (r a - r c)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (c - a)).mul_const (r a - r c)
  rw [← sub_nonpos]
  refine ge_of_tendsto lim ((eventually_gt_atTop 0).mono fun n hn => ?_)
  have := step ((c - a) / n) (div_nonneg (sub_nonneg.2 hac) n.cast_nonneg) n
  rwa [mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hn.ne'), add_sub_cancel] at this

theorem sub_eq_integral {s : ℝ → L} (anti : Antitone s) (max : ∀ a, IsTiltedMaximizer P d a (s a)) {a c : ℝ} (h : a ≤ c) :
    d (s a) - a * val (s a) - (d (s c) - c * val (s c)) = ∫ b in a..c, val (s b) := by
  have := sub_eq_integral_of_increments (V := fun b => b * val (s b) - d (s b)) (r := fun b => val (s b))
    (fun x y e => val_mono (anti e)) h fun x y _ _ =>
      ⟨by linarith [(max x).2 _ (max y).1], by linarith [(max y).2 _ (max x).1]⟩
  linarith

theorem isTiltedMaximizer_step (x : Fil L) (a : ℝ) : IsTiltedMaximizer ⊤ (fun S => ip (ind S) x) a (x.step a) :=
  ⟨trivial, fun S _ => (inner_ind_sub_le x a S).1⟩

theorem product_ind_bot_left (x : Fil L) : ip (ind ⊥) x = 0 := by rw [ind_bot, coneInner_zero_left]

theorem inner_indicator_le_norm_mul_sqrt (S : L) (x : Fil L) : ip (ind S) x ≤ nrm x * √(val S) := by
  have := abs_inner_ind_sub_le S ⊥ x
  rw [product_ind_bot_left, sub_zero, ValLat.d1_comm, ValLat.d1_of_le bot_le, RkLat.val_bot, sub_zero] at this
  exact (le_abs_self _).trans this

theorem isFil_cut {s : ℝ → L} (anti : Antitone s) (left : ∀ a, s a = ⨅ b ∈ Iio a, s b) {R : ℝ} (hR : 0 ≤ R) :
    IsFil fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥ := by
  obtain ⟨t, ht⟩ : ∃ t : ℝ → L, t = fun a => if a ≤ -R then ⊤ else if a ≤ R then s a else ⊥ := ⟨_, rfl⟩
  have low : ∀ a ≤ -R, t a = ⊤ := fun a ha => by simp [ht, ha]
  have high : ∀ a > R, t a = ⊥ := fun a ha => by simp [ht, ha.not_ge, show ¬a ≤ -R by linarith]
  have mid : ∀ a, -R < a → a ≤ R → t a = s a := fun a h₁ h₂ => by simp [ht, h₁.not_ge, h₂]
  have anti' : Antitone t := fun a b hab => by
    rcases le_or_gt a (-R) with h₁ | h₁
    · rw [low a h₁]; exact le_top
    rcases le_or_gt b R with h₂ | h₂
    · rw [mid a h₁ (hab.trans h₂), mid b (h₁.trans_le hab) h₂]; exact anti hab
    · rw [high b h₂]; exact bot_le
  rw [← ht]
  refine ⟨anti', fun a => le_antisymm (le_iInf₂ fun b hb => anti' (le_of_lt hb)) ?_,
    top_le_iff.1 (le_iSup_of_le (-R) (low _ le_rfl).ge), le_bot_iff.1 (iInf_le_of_le (R + 1) (high _ (by simp)).le),
    (integrableOn_of_range anti' low high).1, (integrableOn_of_range anti' low high).2⟩
  rcases le_or_gt a (-R) with h₁ | h₁
  · rw [low a h₁]; exact le_top
  rcases le_or_gt a R with h₂ | h₂
  · rw [mid a h₁ h₂, left a]
    refine le_iInf₂ fun b hb => ?_
    obtain ⟨c, hc, hca⟩ := exists_between (max_lt h₁ hb)
    exact iInf₂_le_of_le c hca ((mid c ((le_max_left _ _).trans_lt hc) (hca.le.trans h₂)).trans_le
      (anti ((le_max_right _ _).trans hc.le)))
  · obtain ⟨c, hc, hca⟩ := exists_between h₂
    exact iInf₂_le_of_le c hca ((high c hc).trans_le bot_le)

section Cut
variable {s : ℝ → L} (hd : IsRealDegreeFunction P d) (anti : Antitone s) (max : ∀ a, IsTiltedMaximizer P d a (s a)) {R : ℝ} {x : Fil L}
  (hx : Within x R) (mid : ∀ a, -R < a → a ≤ R → x.step a = s a)
include hd anti max hx mid

theorem cut_compare {a : ℝ} (h₁ : -R < a) (h₂ : a ≤ R) :
    ip (ind (s a)) x ≤ d (s a) ∧ ip (ind (s a)) x - ip (ind ⊤) x ≤ d (s a) - d ⊤ := by
  have same : ∀ u v, -R ≤ u → u ≤ v → v ≤ R → ∫ b in u..v, val (x.step b) = ∫ b in u..v, val (s b) :=
    fun u v hu huv hv => by
      rw [intervalIntegral.integral_of_le huv, intervalIntegral.integral_of_le huv]
      exact setIntegral_congr_fun measurableSet_Ioc fun b hb => by rw [mid b (hu.trans_lt hb.1) (hb.2.trans hv)]
  constructor
  · have e₁ := sub_eq_integral anti max h₂
    have e₂ := sub_eq_integral x.anti (isTiltedMaximizer_step x) h₂
    have h₃ := (max R).2 ⊥ hd.bot_mem
    have h₄ : ip (ind (s R)) x ≤ R * val (s R) := by
      refine (inner_ind_mono _ (y := const R) fun b => ?_).trans_eq (by rw [coneInner_comm, inner_const_left, mean_ind])
      rcases le_or_gt b R with h | h
      · rw [const_step_of_le h]; exact le_top
      · rw [hx.high b h]; exact bot_le
    rw [same a R h₁.le h₂ le_rfl, mid a h₁ h₂, mid R (h₁.trans_le h₂) le_rfl] at e₂
    rw [hd.bot, RkLat.val_bot] at h₃
    linarith
  · have e₁ := sub_eq_integral anti max h₁.le
    have e₂ := sub_eq_integral x.anti (isTiltedMaximizer_step x) h₁.le
    rw [same (-R) a le_rfl h₁.le h₂, mid a h₁ h₂, hx.low _ le_rfl] at e₂
    linarith [(max (-R)).2 ⊤ hd.top_mem]

theorem nrm_cut_le (hR : 0 < R) {B : ℝ}
    (hB : ∀ y : Fil L, (range y.step).Finite → (∀ a, y.step a ∈ P) → choquet d y ≤ B * nrm y) : nrm x ≤ |B| := by
  have mem : ∀ a, x.step a ∈ P := fun a => by
    rcases le_or_gt a (-R) with h₁ | h₁
    · rw [hx.low a h₁]; exact hd.top_mem
    rcases le_or_gt a R with h₂ | h₂
    · rw [mid a h₁ h₂]; exact (max a).1
    · rw [hx.high a h₂]; exact hd.bot_mem
  have pos : ∀ a > 0, ip (ind (x.step a)) x ≤ d (x.step a) := fun a ha => by
    rcases le_or_gt a R with h | h
    · rw [mid a (by linarith) h]; exact (cut_compare hd anti max hx mid (by linarith) h).1
    · rw [hx.high a h, product_ind_bot_left, hd.bot]
  have neg : ∀ a ≤ 0, ip (ind (x.step a)) x - ip (ind ⊤) x ≤ d (x.step a) - d ⊤ := fun a ha => by
    rcases le_or_gt a (-R) with h | h
    · rw [hx.low a h, sub_self, sub_self]
    · rw [mid a h (by linarith)]; exact (cut_compare hd anti max hx mid h (by linarith)).2
  have key : ∀ δ (hδ : 0 < δ), ip (x.round δ 0 hδ) x ≤ B * nrm (x.round δ 0 hδ) := fun δ hδ => by
    rw [inner_eq_choquet₂]
    refine (choquet_mono (product_ind_bot_left x) hd.bot (hx.finite_round hδ) (fun a ha => pos _ ?_)
      fun a ha => neg _ ?_).trans (hB _ (hx.finite_round hδ) fun a => mem _)
    · have : 0 < ⌈(a - 0) / δ⌉ := Int.ceil_pos.2 (by rw [sub_zero]; positivity)
      rw [zero_add]; positivity
    · have : ⌈(a - 0) / δ⌉ ≤ 0 := Int.ceil_nonpos.2 (by rw [sub_zero]; exact div_nonpos_of_nonpos_of_nonneg ha hδ.le)
      rw [zero_add]; exact mul_nonpos_of_nonneg_of_nonpos hδ.le (by exact_mod_cast this)
  have lim : Tendsto (fun n : ℕ => x.round (1 / (n + 1)) 0 Nat.one_div_pos_of_nat) atTop (𝓝 x) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (dist_comm _ _).trans_le (dist_round _ x)) ?_)
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const √(mass L)
  have sq : ip x x ≤ B * nrm x := le_of_tendsto_of_tendsto'
    (((continuous_coneInner.comp (Continuous.prodMk_left x)).tendsto x).comp lim) ((lim.dist tendsto_const_nhds).const_mul B)
    fun n => key _ _
  rw [coneInner_self] at sq
  nlinarith [le_abs_self B, nrm_nonneg x, abs_nonneg B]
end Cut

theorem integrableOn_of_cut {s : ℝ → L} (anti : Antitone s) {C : ℝ} {x : ℕ → Fil L} (hx : ∀ n, nrm (x n) ≤ C)
    (mid : ∀ (n : ℕ) a, -(n + 1 : ℝ) < a → a ≤ n + 1 → (x n).step a = s a) :
    IntegrableOn (fun a => a * val (s a)) (Ioi 0) ∧ IntegrableOn (fun a => a * (mass L - val (s a))) (Iio 0) := by
  have ev : ∀ a, ∀ᶠ n in atTop, (x n).step a = s a := fun a => by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |a|] with n hn
    exact mid n a (by linarith [neg_abs_le a]) (by linarith [le_abs_self a])
  have meas : ∀ t : ℝ → L, Antitone t → Measurable fun a => val (t a) := fun t ht =>
    Antitone.measurable fun a b h => val_mono (ht h)
  have fatou : ∀ (F : ℕ → ℝ → ℝ) (G : ℝ → ℝ), (∀ n, Measurable (F n)) → Measurable G → (∀ a > 0, 0 ≤ G a) →
      (∀ a, ∀ᶠ n in atTop, F n a = G a) →
      (∀ n, ∫⁻ a in Ioi 0, ENNReal.ofReal (F n a) ≤ ENNReal.ofReal (nrm (x n) ^ 2)) → IntegrableOn G (Ioi 0) :=
    fun F G hF hG pos ev bound => by
      refine ⟨hG.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (ae_restrict_of_forall_mem measurableSet_Ioi pos)).2 (lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := C ^ 2)))⟩
      calc ∫⁻ a in Ioi 0, ENNReal.ofReal (G a) = ∫⁻ a in Ioi 0, liminf (fun n => ENNReal.ofReal (F n a)) atTop :=
            lintegral_congr fun a => ((tendsto_const_nhds.congr' ((ev a).mono fun n hn => by rw [hn])).liminf_eq).symm
        _ ≤ liminf (fun n => ∫⁻ a in Ioi 0, ENNReal.ofReal (F n a)) atTop :=
            lintegral_liminf_le fun n => (hF n).ennreal_ofReal
        _ ≤ ENNReal.ofReal (C ^ 2) := liminf_le_of_frequently_le' (.of_forall fun n => (bound n).trans
            (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (nrm_nonneg _) (hx n) 2)))
  refine ⟨fatou (fun n a => a * val ((x n).step a)) _ (fun n => measurable_id.mul (meas _ (x n).anti))
    (measurable_id.mul (meas _ anti)) (fun a ha => mul_nonneg ha.le (val_nonneg _))
    (fun a => (ev a).mono fun n hn => by rw [hn]) fun n => lintegral_pos_le _, ?_⟩
  have neg := fatou (fun n a => a * (mass L - val ((x n).step (-a)))) (fun a => a * (mass L - val (s (-a))))
    (fun n => measurable_id.mul (((meas _ (x n).anti).comp measurable_neg).const_sub _))
    (measurable_id.mul (((meas _ anti).comp measurable_neg).const_sub _))
    (fun a ha => mul_nonneg ha.le (sub_nonneg.2 (val_le_mass _)))
    (fun a => (ev (-a)).mono fun n hn => by rw [hn]) fun n => lintegral_neg_le _
  rw [← neg_zero] at neg
  simpa using neg.comp_neg_Iio.neg

section Max
variable (hd : IsRealDegreeFunction P d) {h : Fil L} (max : ∀ a, IsTiltedMaximizer P d a (h.step a)) {B : ℝ}
  (hB : ∀ S ∈ P, d S ≤ B * √(val S))
include hd max hB

theorem le_inner_indicator {S : L} (hS : S ∈ P) : d S ≤ ip (ind S) h := by
  have mem : ∀ b, S ⊓ h.step b ∈ P := fun b => P.inf_mem hS (max b).1
  have anti : Antitone fun b => val (S ⊓ h.step b) := fun a b e => val_mono (inf_le_inf_left S (h.anti e))
  have incr : ∀ x y, x ≤ y → y * val (S ⊓ h.step y) - d (S ⊓ h.step y) - (x * val (S ⊓ h.step x) - d (S ⊓ h.step x)) ≤
      (y - x) * val (S ⊓ h.step x) := fun x y hxy => by
    have h₁ := hd.sup _ (mem x) _ (max y).1
    have h₂ := (max y).2 _ (P.sup_mem (mem x) (max y).1)
    have h₃ := ValLat.modular (S ⊓ h.step x) (h.step y)
    rw [inf_assoc, inf_eq_right.2 (h.anti hxy)] at h₁ h₃
    rw [eq_sub_of_add_eq h₃] at h₂
    linarith
  have bound : ∀ n : ℕ, d S ≤ |B| * √(val (h.step n)) +
      ∫ b in (-n : ℝ)..n, (val (S ⊓ h.step b) - if b ≤ 0 then val S else 0) := fun n => by
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    have h₁ := sub_le_integral_of_increments (V := fun b => b * val (S ⊓ h.step b) - d (S ⊓ h.step b)) anti
      (show (-n : ℝ) ≤ n by linarith) incr
    have h₂ := hd.sup _ hS _ (max (-n)).1
    have h₃ := (max (-n)).2 _ (P.sup_mem hS (max (-n)).1)
    have h₄ : d (S ⊓ h.step n) ≤ |B| * √(val (h.step n)) := (hB _ (mem n)).trans (mul_le_mul (le_abs_self B)
      (Real.sqrt_le_sqrt (val_mono inf_le_right)) (Real.sqrt_nonneg _) (abs_nonneg B))
    have h₅ := mul_nonneg hn (val_nonneg (S ⊓ h.step n))
    have anti' : Antitone fun b : ℝ => if b ≤ 0 then val S else 0 := fun a b e => by
      dsimp only
      split_ifs with hb ha ha
      exacts [le_rfl, absurd (e.trans hb) ha, val_nonneg S, le_rfl]
    have h₆ : ∫ b in (-n : ℝ)..n, (if b ≤ 0 then val S else 0) = n * val S := by
      have e : (fun b : ℝ => if b ≤ 0 then val S else 0) = (Iic 0).indicator fun _ => val S := by
        ext b; simp [indicator]
      rw [intervalIntegral.integral_of_le (by linarith), e, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic,
        min_eq_right hn, setIntegral_const, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
      ring
    rw [eq_sub_of_add_eq (ValLat.modular S (h.step (-n)))] at h₃
    rw [intervalIntegral.integral_sub anti.intervalIntegrable anti'.intervalIntegrable, h₆]
    linarith
  have lim := (((tendsto_val_step_high h).sqrt).const_mul |B|).add (intervalIntegral_tendsto_integral
    (integrable_val_inf_step S h) (tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
    tendsto_natCast_atTop_atTop)
  rw [Real.sqrt_zero, mul_zero, zero_add, ← inner_ind_eq_integral₂] at lim
  exact ge_of_tendsto' lim bound

omit hB in
theorem product_ind_step_le_degree (a : ℝ) : ip (ind (h.step a)) h ≤ d (h.step a) := by
  have lim := (((tendsto_val_step_high h).sqrt).const_mul (nrm h)).const_add (d (h.step a))
  rw [Real.sqrt_zero, mul_zero, add_zero] at lim
  refine ge_of_tendsto lim ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop a] with n hn
  have e₁ := sub_eq_integral h.anti max hn
  have e₂ := sub_eq_integral h.anti (isTiltedMaximizer_step h) hn
  have h₃ := (max n).2 ⊥ hd.bot_mem
  have h₄ := inner_indicator_le_norm_mul_sqrt (h.step n) h
  have h₅ := mul_nonneg (n.cast_nonneg (α := ℝ)) (val_nonneg (h.step n))
  rw [hd.bot, RkLat.val_bot] at h₃
  linarith
end Max

theorem le_sqrt_of_choquet (h0 : d ⊥ = 0) (bot : ⊥ ∈ P) (top : ⊤ ∈ P) {B : ℝ}
    (hB : ∀ y : Fil L, (range y.step).Finite → (∀ a, y.step a ∈ P) → choquet d y ≤ B * nrm y) {S : L} (hS : S ∈ P) :
    d S ≤ B * √(val S) := by
  have := hB (ind S) (finite_ind S) fun a => by rw [ind_step]; split_ifs <;> assumption
  rwa [choquet_ind h0, ← Real.sqrt_sq (nrm_nonneg _), nrm_ind_sq] at this

theorem IsRealDegreeFunction.exists_fil (hd : IsRealDegreeFunction P d) {B : ℝ}
    (hB : ∀ y : Fil L, (range y.step).Finite → (∀ a, y.step a ∈ P) → choquet d y ≤ B * nrm y) :
    ∃ h : Fil L, (∀ S ∈ P, d S ≤ ip (ind S) h) ∧ (∀ a, h.step a ∈ P ∧ d (h.step a) = ip (ind (h.step a)) h) ∧
      nrm h ≤ |B| := by
  obtain ⟨s, anti, left, top, bot, max⟩ := hd.exists_chain
  have pos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => by positivity
  let x : ℕ → Fil L := fun n => .of _ (isFil_cut anti left (pos n).le)
  have within : ∀ n, Within (x n) (n + 1) := fun n => ⟨fun a ha => ite_eq_left ha, fun a ha =>
    (ite_eq_right (by linarith [pos n])).trans (ite_eq_right ha.not_ge)⟩
  have mid : ∀ (n : ℕ) a, -(n + 1 : ℝ) < a → a ≤ n + 1 → (x n).step a = s a := fun n a h₁ h₂ =>
    (ite_eq_right h₁.not_ge).trans (ite_eq_left h₂)
  have norm : ∀ n, nrm (x n) ≤ |B| := fun n => nrm_cut_le hd anti max (within n) (mid n) (pos n) hB
  have int := integrableOn_of_cut anti norm mid
  let h : Fil L := ⟨s, anti, left, top, bot, int.1, int.2⟩
  have le : ∀ S ∈ P, d S ≤ ip (ind S) h := fun S hS =>
    le_inner_indicator (h := h) hd max (fun _ => le_sqrt_of_choquet hd.bot hd.bot_mem hd.top_mem hB) hS
  refine ⟨h, le, fun a => ⟨(max a).1, (le _ (max a).1).antisymm (product_ind_step_le_degree (h := h) hd max a)⟩, ?_⟩
  have cut : ∀ n : ℕ, h.clip (n + 1 : ℕ) = x n := fun n => by
    ext a
    rw [step_clip_eq_ite, NNReal.coe_natCast, Nat.cast_succ]
  have lim := ((tendsto_dist_clip h).comp (tendsto_add_atTop_nat 1)).add_const |B|
  rw [zero_add] at lim
  refine ge_of_tendsto' lim fun n => ?_
  rw [Function.comp_apply, cut]
  exact (dist_triangle h (x n) 0).trans (add_le_add le_rfl (norm n))

end HNExistence
end AbcFoundations
