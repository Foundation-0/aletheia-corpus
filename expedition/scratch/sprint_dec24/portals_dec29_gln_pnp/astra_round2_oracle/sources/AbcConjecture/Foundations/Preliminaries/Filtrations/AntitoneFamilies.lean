module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.StepIntegrals
public import AbcConjecture.Foundations.Preliminaries.Filtrations.Centering

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace Fil
open HCone ValLat
variable {L : Type*} [RkLat L] {s s' : ℝ → L} {x y : Fil L}

structure Stair (s : ℝ → L) : Prop where
  anti : Antitone s
  low : ∃ a, s a = ⊤
  high : ∃ a, s a = ⊥

theorem Within.stair {R : ℝ} (h : Within x R) : Stair x.step :=
  ⟨x.anti, ⟨_, h.low _ le_rfl⟩, ⟨R + 1, h.high _ (by simp)⟩⟩

theorem stair_of_finite (h : (range x.step).Finite) : Stair x.step :=
  let ⟨_, hR⟩ := exists_within h
  hR.stair

theorem Stair.exists_range (h : Stair s) : ∃ R, 0 ≤ R ∧ (∀ a ≤ -R, s a = ⊤) ∧ ∀ a ≥ R, s a = ⊥ := by
  obtain ⟨a, ha⟩ := h.low
  obtain ⟨b, hb⟩ := h.high
  refine ⟨|a| + |b|, by positivity, fun c hc => top_le_iff.1 (ha ▸ h.anti ?_),
    fun c hc => le_bot_iff.1 (hb ▸ h.anti ?_)⟩
  · linarith [neg_abs_le a, abs_nonneg b]
  · linarith [le_abs_self b, abs_nonneg a]

theorem Stair.sub (h : Stair s) (c : ℝ) : Stair fun a => s (a - c) := by
  obtain ⟨a, ha⟩ := h.low
  obtain ⟨b, hb⟩ := h.high
  exact ⟨fun _ _ e => h.anti (sub_le_sub_right e c), ⟨a + c, by simpa⟩, ⟨b + c, by simpa⟩⟩

theorem Stair.inf (h : Stair s) (h' : Stair s') : Stair fun a => s a ⊓ s' a := by
  obtain ⟨R, -, low, high⟩ := h.exists_range
  obtain ⟨R', -, low', -⟩ := h'.exists_range
  refine ⟨h.anti.inf h'.anti, ⟨min (-R) (-R'), ?_⟩, ⟨R, by rw [high R le_rfl, bot_inf_eq]⟩⟩
  rw [low _ (min_le_left _ _), low' _ (min_le_right _ _), inf_idem]

theorem Stair.sup (h : Stair s) (h' : Stair s') : Stair fun a => s a ⊔ s' a := by
  obtain ⟨R, -, low, high⟩ := h.exists_range
  obtain ⟨R', -, -, high'⟩ := h'.exists_range
  refine ⟨h.anti.sup h'.anti, ⟨-R, by rw [low _ le_rfl, top_sup_eq]⟩, ⟨max R R', ?_⟩⟩
  rw [high _ (le_max_left _ _), high' _ (le_max_right _ _), sup_idem]

def lev (s : ℝ → L) (a : ℝ) : ℝ := val (s a) - if a < 0 then mass L else 0

theorem Stair.integrable_lev (h : Stair s) : Integrable (lev s) := by
  obtain ⟨R, hR, low, high⟩ := h.exists_range
  have h₁ : Antitone fun a => val (s a) := fun a b e => ValLat.val_mono (h.anti e)
  have h₂ : Antitone fun a : ℝ => if a < 0 then mass L else 0 := fun a b e => by
    dsimp only
    split_ifs with hb ha ha
    exacts [le_rfl, absurd (e.trans_lt hb) ha, RkLat.mass_nonneg, le_rfl]
  have int : IntegrableOn (lev s) (Icc (-R) R) := ((h₁.antitoneOn _).integrableOn_isCompact isCompact_Icc).sub
    ((h₂.antitoneOn _).integrableOn_isCompact isCompact_Icc)
  refine int.integrable_of_forall_notMem_eq_zero fun a ha => ?_
  rcases not_and_or.1 ha with h | h
  · rw [lev, low a (not_le.1 h).le, ite_eq_left (by linarith), mass, sub_self]
  · rw [lev, high a (not_le.1 h).le, ite_eq_right (by linarith), RkLat.val_bot, sub_self]

theorem rel_eq_lev (s s' : ℝ → L) (a : ℝ) : rel (s a) (s' a) = lev s a - lev (fun a => s a ⊓ s' a) a := by
  rw [rel, lev, lev]; ring

theorem rel_eq_lev_sup (s s' : ℝ → L) (a : ℝ) : rel (s a) (s' a) = lev (fun a => s a ⊔ s' a) a - lev s' a := by
  rw [rel_eq_sup, lev, lev]; ring

theorem Stair.integrable_rel (h : Stair s) (h' : Stair s') : Integrable fun a => rel (s a) (s' a) := by
  simp only [rel_eq_lev s s']
  exact h.integrable_lev.sub (h.inf h').integrable_lev

theorem Stair.integral_rel (h : Stair s) (h' : Stair s') :
    ∫ a, rel (s a) (s' a) = (∫ a, lev s a) - ∫ a, lev (fun a => s a ⊓ s' a) a := by
  simp only [rel_eq_lev s s']
  exact integral_sub h.integrable_lev (h.inf h').integrable_lev

theorem Stair.integral_rel_sup (h : Stair s) (h' : Stair s') :
    ∫ a, rel (s a) (s' a) = (∫ a, lev (fun a => s a ⊔ s' a) a) - ∫ a, lev s' a := by
  simp only [rel_eq_lev_sup s s']
  exact integral_sub (h.sup h').integrable_lev h'.integrable_lev

theorem within_zero : Within (0 : Fil L) 0 :=
  ⟨fun a ha => const_step_of_le (by simpa using ha), fun _ ha => const_step_of_lt ha⟩

theorem integral_lev_zero : ∫ a, lev (0 : Fil L).step a = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  rcases lt_or_gt_of_ne (show a ≠ 0 from ha) with h | h
  · rw [lev, zero_step, ite_eq_left h.le, ite_eq_left h, mass, sub_self, Pi.zero_apply]
  · rw [lev, zero_step, ite_eq_right h.not_ge, ite_eq_right h.not_gt, RkLat.val_bot, sub_self, Pi.zero_apply]

theorem Stair.mean_eq (h : Stair x.step) : x.mean = ∫ a, lev x.step a := by
  have h₀ : Stair (0 : Fil L).step := within_zero.stair
  have int : Integrable (fun p : ℝ × ℝ => p.1 - p.2) (law2 x 0) := (integrable_fst x 0).sub (integrable_snd x 0)
  have pos := integral_posPart_sub x 0
  have neg := integral_posPart_sub 0 x
  rw [jointLaw_swap x 0, integral_map measurable_swap.aemeasurable (by fun_prop), h₀.integral_rel h,
    integral_lev_zero] at neg
  rw [h.integral_rel h₀] at pos
  have diff : ∫ p, (max (p.1 - p.2) 0 - max (-(p.1 - p.2)) 0) ∂law2 x 0 = x.mean := by
    simp only [max_zero_sub_max_neg_zero_eq_self]
    rw [integral_sub (integrable_fst x 0) (integrable_snd x 0), ← mean_eq_fst, ← mean_eq_snd, mean_zero, sub_zero]
  have int' : Integrable (fun p : ℝ × ℝ => max (-(p.1 - p.2)) 0) (law2 x 0) := int.neg.pos_part
  rw [integral_sub int.pos_part int', pos] at diff
  simp only [Prod.fst_swap, Prod.snd_swap, inf_comm ((0 : Fil L).step _)] at neg
  simp only [neg_sub, neg] at diff
  linarith

theorem Stair.integrableOn_ell (hx : Stair x.step) (hy : Stair y.step) : IntegrableOn (ell x y) (Ioi 0) := by
  obtain ⟨R, hR, low, high⟩ := hx.exists_range
  obtain ⟨R', hR', low', high'⟩ := hy.exists_range
  have wx : Within x (R + R') := ⟨fun a ha => low a (by linarith), fun a ha => high a (by linarith)⟩
  have wy : Within y (R + R') := ⟨fun a ha => low' a (by linarith), fun a ha => high' a (by linarith)⟩
  have anti : Antitone (ell x y) := fun r r' e =>
    integral_mono (hx.integrable_rel (hy.sub r')) (hx.integrable_rel (hy.sub r)) fun a =>
      rel_anti_right _ (y.anti (sub_le_sub_left e a))
  refine Integrable.mono' (g := (Ioc 0 (2 * (R + R'))).indicator fun _ => 2 * (R + R') * mass L)
    ((integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
    anti.measurable.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr => ?_)
  rw [Real.norm_of_nonneg (ell_nonneg x y r)]
  refine ell_le_of_near wx wy (fun a => ?_) hr
  rw [rel]
  linarith [RkLat.val_le_mass (x.step a), RkLat.val_nonneg (x.step a ⊓ y.step a)]

theorem ae_eventually_step_eq (hx : (range x.step).Finite) : ∀ᵐ a, ∀ᶠ b in 𝓝 a, x.step b = x.step a := by
  have anti : Antitone fun a => val (x.step a) := fun a b e => ValLat.val_mono (x.anti e)
  filter_upwards [compl_mem_ae_iff.2 (anti.countable_not_continuousAt.measure_zero volume)] with a ha
  have cont : ContinuousAt (fun a => val (x.step a)) a := not_not.1 ha
  have fin : ((val '' range x.step) \ {val (x.step a)}).Finite := (hx.image _).sdiff
  filter_upwards [cont.eventually (fin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with b hb
  have e : val (x.step b) = val (x.step a) := by
    by_contra ne
    exact hb ⟨mem_image_of_mem _ (mem_range_self b), ne⟩
  rcases le_total a b with h | h
  · exact eq_of_le_of_val_le (x.anti h) e.ge
  · exact (eq_of_le_of_val_le (x.anti h) e.le).symm

theorem dense_setOf_finite : Dense {y : Fil L | (range y.step).Finite} :=
  Metric.dense_iff.2 fun x _ hε =>
    let ⟨y, _, hy, _, h⟩ := exists_finite_near x hε
    ⟨y, by rwa [Metric.mem_ball, dist_comm], hy⟩

theorem finite_addConst (hx : (range x.step).Finite) (c : ℝ) : (range (x.addConst c).step).Finite :=
  hx.subset (range_subset_iff.2 fun a => mem_range_self (a - c))

theorem finite_zero : (range (0 : Fil L).step).Finite :=
  (toFinite {⊤, ⊥}).subset (range_subset_iff.2 fun a => by rw [zero_step]; split_ifs <;> simp)

theorem finite_smul (hx : (range x.step).Finite) (t : ℝ≥0) : (range (t • x).step).Finite := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [HCone.zero_smul]; exact finite_zero
  · exact hx.subset (range_subset_iff.2 fun a => ⟨a / t, (smul_step ht x a).symm⟩)

theorem isometry_addConst (c : ℝ) : Isometry fun x : Fil L => x.addConst c :=
  Isometry.of_dist_eq fun x y => dist_addConst x y c

theorem continuous_mean : Continuous (mean : Fil L → ℝ) := by
  have e : (mean : Fil L → ℝ) = fun x => ip (const 1) x := funext fun x => by rw [inner_const_left, one_mul]
  rw [e]
  exact continuous_coneInner.comp (Continuous.prodMk_right _)

theorem centering_zero : (0 : Fil L).ctr = 0 := by rw [ctr, mean_zero, neg_zero, addConst_zero]

theorem centering_smul (t : ℝ≥0) (x : Fil L) : (t • x).ctr = t • x.ctr := by
  rcases eq_or_ne t 0 with rfl | ht
  · rw [HCone.zero_smul, HCone.zero_smul, centering_zero]
  · ext a
    rw [ctr, ctr, addConst_step, smul_step ht, smul_step ht, addConst_step, mean_smul]
    congr 1
    field_simp

end Fil
end AbcFoundations
