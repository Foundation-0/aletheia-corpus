module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.LayerCake
public import AbcConjecture.Foundations.Preliminaries.ValuedLattices.Inequalities

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.Fil.GradingLaws
open HCone
variable {L : Type*} [RkLat L]

private def cut (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem cut_eq (s : ℝ) : cut s = fun a => (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a := by
  funext a
  simp only [cut, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem abs_cut (s a : ℝ) : |cut s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [cut, indicator, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> simp [h₁, h₂, not_le.1, not_lt.2]

private theorem integrable_ind (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem integral_ind (a b : ℝ) : ∫ t, (Ioc a b).indicator (1 : ℝ → ℝ) t = max (b - a) 0 := by
  rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc]

private theorem integrable_cut' (s : ℝ) : Integrable (cut s) := by
  rw [cut_eq]; exact (integrable_ind _ _).sub (integrable_ind _ _)

private theorem integral_cut (s : ℝ) : ∫ a, cut s a = s := by
  rw [cut_eq, integral_sub (integrable_ind _ _) (integrable_ind _ _), integral_ind, integral_ind, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self]

private theorem integral_abs_cut (s : ℝ) : ∫ a, |cut s a| = |s| := by
  simp only [abs_cut]
  rw [integral_add (integrable_ind _ _) (integrable_ind _ _), integral_ind, integral_ind, sub_zero, zero_sub,
    max_zero_add_max_neg_zero_eq_abs_self]

private theorem integrable_cut_mul (x y : Fil L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => cut q.1.1 q.2 * q.1.2) ((law2 x y).prod volume) := by
  have meas : Measurable fun q : (ℝ × ℝ) × ℝ => cut q.1.1 q.2 * q.1.2 := by
    refine Measurable.mul (Measurable.sub ?_ ?_) (by fun_prop)
    · exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const measurable_const
    · exact Measurable.ite (measurableSet_le measurable_snd measurable_const) measurable_const measurable_const
  refine (integrable_prod_iff meas.aestronglyMeasurable).2 ⟨.of_forall fun p => (integrable_cut' p.1).mul_const p.2, ?_⟩
  simp only [Real.norm_eq_abs, abs_mul, integral_mul_const, integral_abs_cut]
  simpa only [abs_mul] using (integrable_fst_mul_snd x y).abs

private theorem layer_eq (x y : Fil L) (a : ℝ) :
    ip (ind (x.step a)) y - (if a ≤ 0 then y.mean else 0) = ∫ p, cut p.1 a * p.2 ∂law2 x y := by
  have int : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (law2 x y) :=
    ((integrable_snd x y).indicator (measurableSet_le (f := fun _ => a) measurable_const measurable_fst)).congr
      (.of_forall fun p => by simp [indicator])
  rw [inner_indicator_step_eq_integral, mean_eq_snd x y]
  split_ifs with h
  · rw [← integral_sub int (integrable_snd x y)]
    exact integral_congr_ae (.of_forall fun p => by simp [cut, h, sub_mul])
  · rw [sub_zero]
    exact integral_congr_ae (.of_forall fun p => by simp [cut, h])

theorem integrable_layer (x y : Fil L) :
    Integrable fun a => ip (ind (x.step a)) y - if a ≤ 0 then y.mean else 0 := by
  simp only [layer_eq]
  exact (integrable_cut_mul x y).integral_prod_right

theorem inner_eq_integral_steps (x y : Fil L) : ip x y = ∫ a, (ip (ind (x.step a)) y - if a ≤ 0 then y.mean else 0) := by
  simp only [layer_eq]
  rw [← integral_integral_swap (integrable_cut_mul x y), ip_eq_integral_law2]
  simp only [integral_mul_const, integral_cut]

theorem integrable_val_inf_step (S : L) (x : Fil L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [inner_indicator_indicator₂, mean_ind, inf_comm S] using integrable_layer x (ind S)

theorem inner_indicator_eq_integral (S : L) (x : Fil L) :
    ip (ind S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  simpa only [inner_indicator_indicator₂, mean_ind, inf_comm S, coneInner_comm x] using inner_eq_integral_steps x (ind S)

theorem dist_ind_sq (S T : L) : dist (ind S) (ind T) ^ 2 = ValLat.d1 S T := by
  rw [dist_sq_eq, nrm_ind_sq, nrm_ind_sq, inner_indicator_indicator₂, ValLat.d1_eq_add_sub]

theorem tendsto_val_step_left (x : Fil L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  have lim := tendsto_measure_biInter_gt (μ := x.law) (a := -a) (s := fun r => Ici (-r))
    (fun _ _ => measurableSet_Ici.nullMeasurableSet) (fun i j _ h => Ici_subset_Ici.2 (neg_le_neg h))
    ⟨-a + 1, by simp, measure_ne_top _ _⟩
  have e : ⋂ r > -a, Ici (-r) = Ici a := by
    ext s
    simp only [mem_iInter, mem_Ici]
    exact ⟨fun h => le_of_forall_lt_imp_le_of_dense fun b hb => by simpa using h (-b) (neg_lt_neg hb),
      fun h r hr => by linarith⟩
  rw [e] at lim
  have neg : Tendsto (fun b : ℝ => -b) (𝓝[<] a) (𝓝[>] (-a)) := tendsto_neg_nhdsLT
  simpa only [← law_Ici, Function.comp_def, neg_neg, Measure.real] using
    ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp lim).comp neg

theorem tendsto_ind_step_left (x : Fil L) (a : ℝ) :
    Tendsto (fun b => ind (x.step b)) (𝓝[<] a) (𝓝 (ind (x.step a))) := by
  have lim : Tendsto (fun b => √(val (x.step b) - val (x.step a))) (𝓝[<] a) (𝓝 0) := by
    simpa using ((tendsto_val_step_left x a).sub_const (val (x.step a))).sqrt
  refine tendsto_iff_dist_tendsto_zero.2 (lim.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with b hb
  rw [← ValLat.d1_of_le (x.anti (le_of_lt hb)), ValLat.d1_comm, ← dist_ind_sq, Real.sqrt_sq dist_nonneg]

theorem tendsto_inner_indicator_step_left (x y : Fil L) (a : ℝ) :
    Tendsto (fun b => ip (ind (x.step b)) y) (𝓝[<] a) (𝓝 (ip (ind (x.step a)) y)) :=
  ((continuous_coneInner.comp (Continuous.prodMk_left y)).tendsto _).comp (tendsto_ind_step_left x a)

theorem tendsto_val_inf_step_left (S : L) (x : Fil L) (a : ℝ) :
    Tendsto (fun b => val (S ⊓ x.step b)) (𝓝[<] a) (𝓝 (val (S ⊓ x.step a))) := by
  simpa only [inner_indicator_indicator₂, inf_comm S] using tendsto_inner_indicator_step_left x (ind S) a

theorem le_of_ae_of_left {f g : ℝ → ℝ} {a u v : ℝ} (ae : ∀ᵐ b, b < a → f b ≤ g b)
    (hf : Tendsto f (𝓝[<] a) (𝓝 u)) (hg : Tendsto g (𝓝[<] a) (𝓝 v)) : u ≤ v := by
  refine le_of_tendsto_of_tendsto_of_frequently hf hg ((nhdsLT_basis a).frequently_iff.2 fun l hl => ?_)
  obtain ⟨b, hb, mem⟩ := (Measure.dense_of_ae ae).exists_between hl
  exact ⟨b, mem, hb mem.2⟩

theorem eq_of_ae_of_left {f g : ℝ → ℝ} (ae : f =ᵐ[volume] g) {a : ℝ}
    (hf : Tendsto f (𝓝[<] a) (𝓝 (f a))) (hg : Tendsto g (𝓝[<] a) (𝓝 (g a))) : f a = g a :=
  le_antisymm (le_of_ae_of_left (ae.mono fun _ h _ => h.le) hf hg) (le_of_ae_of_left (ae.mono fun _ h _ => h.ge) hg hf)

theorem ae_eq_of_integral_le {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (le : ∀ᵐ a, f a ≤ g a)
    (h : ∫ a, g a ≤ ∫ a, f a) : f =ᵐ[volume] g :=
  (integral_eq_iff_of_ae_le hf hg le).1 ((integral_mono_ae hf hg le).antisymm h)

theorem choquet_eq_integral {deg : L → ℝ} {x : Fil L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    choquet deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi, choquet]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem inner_indicator_top₂ (x : Fil L) : ip (ind ⊤) x = x.mean := by rw [ind_top, inner_const_left, one_mul]

theorem inner_eq_choquet (z x : Fil L) : ip z x = choquet (fun S => ip (ind S) x) z := by
  rw [choquet_eq_integral] <;> simp only [inner_indicator_top₂]
  exacts [inner_eq_integral_steps z x, integrable_layer z x]

end AbcFoundations.Fil.GradingLaws
