module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.Flat

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.Fil.Flat
open HCone
variable {L : Type*} [RkLat L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g h : Ω → ℝ} {x y z : Fil L} {A B : Set Ω} {S T : L}

theorem nrm_sq (hx : Φ.Rep f x) : nrm x ^ 2 = ∫ ω, f ω ^ 2 ∂ν := by
  rw [← coneInner_self, Φ.ip_eq hx hx]
  simp only [sq]

theorem dist_sq (hx : Φ.Rep f x) (hy : Φ.Rep g y) : dist x y ^ 2 = ∫ ω, (f ω - g ω) ^ 2 ∂ν := by
  have i₁ := (Φ.memLp hx).integrable_sq
  have i₂ := (Φ.memLp hy).integrable_sq
  have i₃ : Integrable (fun ω => 2 * (f ω * g ω)) ν := ((Φ.memLp hx).integrable_mul (Φ.memLp hy)).const_mul 2
  have i₄ : Integrable (fun ω => f ω ^ 2 + g ω ^ 2) ν := i₁.add i₂
  rw [dist_sq_eq, nrm_sq hx, nrm_sq hy, Φ.ip_eq hx hy, ← integral_add i₁ i₂, ← integral_const_mul,
    ← integral_sub i₄ i₃]
  congr 1
  ext ω
  ring

theorem unique (hx : Φ.Rep f x) (hy : Φ.Rep f y) : x = y := by
  simpa using dist_sq hx hy

theorem zero (Φ : Flat L ν) : Φ.Rep (fun _ => 0) 0 := by
  obtain ⟨x, hx⟩ := Φ.ex (f := fun _ => 0) measurable_const MemLp.zero'
  simpa using Φ.smul 0 hx

theorem real_univ (Φ : Flat L ν) : ν.real univ = mass L := by
  rw [← law_univ 0, Φ.law Φ.zero, map_measureReal_apply measurable_const .univ, preimage_univ]

theorem val_step (hx : Φ.Rep f x) (a : ℝ) : val (x.step a) = ν.real (f ⁻¹' Ici a) := by
  rw [← law_Ici, Φ.law hx, map_measureReal_apply (Φ.meas hx) measurableSet_Ici]

theorem integral_law (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) : ∫ t, F t ∂x.law = ∫ ω, F (f ω) ∂ν := by
  rw [Φ.law hx, integral_map (Φ.meas hx).aemeasurable hF.aestronglyMeasurable]

theorem integrable_law (hx : Φ.Rep f x) {F : ℝ → ℝ} (hF : Measurable F) :
    Integrable F x.law ↔ Integrable (fun ω => F (f ω)) ν := by
  rw [Φ.law hx, integrable_map_measure hF.aestronglyMeasurable (Φ.meas hx).aemeasurable]
  rfl

structure RepresentsEvent (Φ : Flat L ν) (A : Set Ω) (S : L) : Prop where
  meas : MeasurableSet A
  rep : Φ.Rep (A.indicator 1) (ind S)

theorem RepresentsEvent.inner_ind_eq_setIntegral (hS : Φ.RepresentsEvent A S) (hx : Φ.Rep f x) : ip (ind S) x = ∫ ω in A, f ω ∂ν := by
  rw [Φ.ip_eq hS.rep hx, ← integral_indicator hS.meas]
  simp only [← indicator_mul_left, Pi.one_apply, one_mul]

theorem RepresentsEvent.val_inf (hS : Φ.RepresentsEvent A S) (hT : Φ.RepresentsEvent B T) : val (S ⊓ T) = ν.real (A ∩ B) := by
  rw [← inner_indicator_indicator₂, hS.inner_ind_eq_setIntegral hT.rep, integral_indicator_one hT.meas, measureReal_restrict_apply hT.meas, inter_comm]

theorem RepresentsEvent.val_eq (hS : Φ.RepresentsEvent A S) : val S = ν.real A := by simpa using hS.val_inf hS

theorem RepresentsEvent.mono (hS : Φ.RepresentsEvent A S) (hT : Φ.RepresentsEvent B T) (h : A ⊆ B) : S ≤ T :=
  inf_eq_left.1 (ValLat.eq_of_le_of_val_le inf_le_left (by rw [hS.val_inf hT, inter_eq_left.2 h, hS.val_eq]))

variable [IsFiniteMeasure ν]
theorem exists_ev (Φ : Flat L ν) (hA : MeasurableSet A) : ∃ S, Φ.RepresentsEvent A S := by
  obtain ⟨x, hx⟩ := Φ.ex (measurable_one.indicator hA) ((memLp_const (1 : ℝ)).indicator hA)
  refine ⟨x.step 1, hA, ?_⟩
  have one : ∀ {a : ℝ}, 0 < a → a ≤ 1 → A.indicator (1 : Ω → ℝ) ⁻¹' Ici a = A := fun h₀ h₁ => by
    ext ω
    by_cases hω : ω ∈ A <;> simp [hω, h₀, h₁]
  have range : ∀ ω, A.indicator (1 : Ω → ℝ) ω ∈ Icc (0 : ℝ) 1 := fun ω => by by_cases hω : ω ∈ A <;> simp [hω]
  convert hx
  ext1
  funext a
  rcases le_or_gt a 0 with h₀ | h₀
  · rw [ind_step_of_nonpos _ h₀, eq_comm]
    refine RkLat.eq_top_of_val ?_
    rw [val_step hx, eq_univ_of_forall (s := _ ⁻¹' Ici a) fun ω => h₀.trans (range ω).1, Φ.real_univ]
  rcases le_or_gt a 1 with h₁ | h₁
  · rw [ind_step_of_mem _ h₀ h₁]
    exact ValLat.eq_of_le_of_val_le (x.anti h₁) (by rw [val_step hx, val_step hx, one h₀ h₁, one one_pos le_rfl])
  · rw [ind_step_of_one_lt _ h₁, eq_comm]
    refine RkLat.eq_bot_of_val ?_
    rw [val_step hx, eq_empty_of_forall_notMem (s := _ ⁻¹' Ici a) fun ω hω => ((range ω).2.trans_lt h₁).not_ge hω,
      measureReal_empty]

theorem RepresentsEvent.inf (hS : Φ.RepresentsEvent A S) (hT : Φ.RepresentsEvent B T) : Φ.RepresentsEvent (A ∩ B) (S ⊓ T) := by
  obtain ⟨U, hU⟩ := Φ.exists_ev (hS.meas.inter hT.meas)
  rwa [← ValLat.eq_of_le_of_val_le (le_inf (hU.mono hS inter_subset_left) (hU.mono hT inter_subset_right))
    (by rw [hS.val_inf hT, hU.val_eq])]

theorem RepresentsEvent.sup (hS : Φ.RepresentsEvent A S) (hT : Φ.RepresentsEvent B T) : Φ.RepresentsEvent (A ∪ B) (S ⊔ T) := by
  obtain ⟨U, hU⟩ := Φ.exists_ev (hS.meas.union hT.meas)
  have modular := ValLat.modular S T
  rw [hS.val_inf hT, hS.val_eq, hT.val_eq, ← measureReal_union_add_inter hT.meas, ← hU.val_eq] at modular
  rwa [ValLat.eq_of_le_of_val_le (sup_le (hS.mono hU subset_union_left) (hT.mono hU subset_union_right))
    (by linarith)]

theorem ev_step (hx : Φ.Rep f x) (a : ℝ) : Φ.RepresentsEvent (f ⁻¹' Ici a) (x.step a) := by
  obtain ⟨S, hS⟩ := Φ.exists_ev (Φ.meas hx measurableSet_Ici)
  have int : Integrable f ν := (Φ.memLp hx).integrable one_le_two
  have i₁ : Integrable (fun p : ℝ × ℝ => max (p.2 - a) 0) (law2 (ind S) x) :=
    ((integrable_snd _ _).sub (integrable_const a)).pos_part
  have i₂ : Integrable (fun p : ℝ × ℝ => a * p.1) (law2 (ind S) x) := (integrable_fst _ _).const_mul a
  have i₃ : Integrable (fun p : ℝ × ℝ => p.1 * p.2 - a * p.1) (law2 (ind S) x) :=
    (integrable_fst_mul_snd _ _).sub i₂
  have e₁ : ∫ p, max (p.2 - a) 0 ∂law2 (ind S) x = ∫ ω in f ⁻¹' Ici a, (f ω - a) ∂ν := by
    rw [← integral_map (f := fun t => max (t - a) 0) measurable_snd.aemeasurable (by fun_prop), map_snd_jointLaw,
      integral_law hx (by fun_prop), ← integral_indicator hS.meas]
    congr 1
    ext ω
    by_cases hω : a ≤ f ω
    · rw [indicator_of_mem (s := f ⁻¹' Ici a) hω, max_eq_left (sub_nonneg.2 hω)]
    · rw [indicator_of_notMem (s := f ⁻¹' Ici a) hω, max_eq_right (sub_nonpos.2 (not_le.1 hω).le)]
  have e₂ : ∫ p, (p.1 * p.2 - a * p.1) ∂law2 (ind S) x = ∫ ω in f ⁻¹' Ici a, (f ω - a) ∂ν := by
    rw [integral_sub (integrable_fst_mul_snd _ _) i₂, integral_const_mul, ← Fil.ip_eq_integral_law2, ← mean_eq_fst, mean_ind,
      hS.inner_ind_eq_setIntegral hx, hS.val_eq, integral_sub int.integrableOn (integrable_const a).integrableOn, setIntegral_const,
      smul_eq_mul, mul_comm]
  have range : ∀ᵐ p ∂law2 (ind S) x, p.1 ∈ Icc (0 : ℝ) 1 := by
    refine ae_of_ae_map measurable_fst.aemeasurable ?_
    rw [map_fst_jointLaw, Φ.law hS.rep]
    refine (ae_map_iff (Φ.meas hS.rep).aemeasurable measurableSet_Icc).2 (ae_of_all _ fun ω => ?_)
    by_cases hω : ω ∈ f ⁻¹' Ici a <;> simp only [hω, indicator_of_mem, indicator_of_notMem, not_false_eq_true] <;> simp
  have le : (fun p : ℝ × ℝ => p.1 * p.2 - a * p.1) ≤ᵐ[law2 (ind S) x] fun p => max (p.2 - a) 0 :=
    range.mono fun p hp => by
      nlinarith [mul_nonneg hp.1 (sub_nonneg.2 (le_max_left (p.2 - a) 0)),
        mul_nonneg (sub_nonneg.2 hp.2) (le_max_right (p.2 - a) 0)]
  have sub : Ici (1 : ℝ) ×ˢ (univ : Set ℝ) ≤ᵐ[law2 (ind S) x] Ici (1 : ℝ) ×ˢ Ici a := by
    filter_upwards [range, (integral_eq_iff_of_ae_le i₃ i₁ le).1 (e₂.trans e₁.symm)] with p hp eq mem
    have one : p.1 = 1 := le_antisymm hp.2 mem.1
    rw [one] at eq
    exact ⟨mem.1, mem_Ici.2 (by linarith [le_max_right (p.2 - a) 0])⟩
  have below : S ≤ x.step a := inf_eq_left.1 (ValLat.eq_of_le_of_val_le inf_le_left (by
    have := ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae sub)
    rwa [← Measure.real, ← Measure.real, jointLaw_Ici_prod_Ici, jointLaw_Ici_prod_univ, ind_step_one] at this))
  rwa [← ValLat.eq_of_le_of_val_le below (by rw [val_step hx, hS.val_eq])]

theorem jointLaw_eq_map (hx : Φ.Rep f x) (hy : Φ.Rep g y) : law2 x y = ν.map fun ω => (f ω, g ω) :=
  jointLaw_unique _ _ fun a b => by
    rw [map_measureReal_apply ((Φ.meas hx).prodMk (Φ.meas hy)) (measurableSet_Ici.prod measurableSet_Ici),
      (ev_step hx a).val_inf (ev_step hy b)]
    rfl

theorem integral_mul_eq_zero (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z)
    (inf : ∀ a b, 0 ≤ ip (ind (y.step a ⊓ z.step b)) x) (sup : ∀ a b, 0 ≤ ip (ind (y.step a ⊔ z.step b)) x)
    (hy0 : ∀ a, ip (ind (y.step a)) x = 0) (hz0 : ∀ b, ip (ind (z.step b)) x = 0) {F : ℝ × ℝ → ℝ}
    (hF : Measurable F) (int' : Integrable (fun ω => f ω * F (g ω, h ω)) ν) : ∫ ω, f ω * F (g ω, h ω) ∂ν = 0 := by
  have int : Integrable f ν := (Φ.memLp hx).integrable one_le_two
  refine integral_mul_eq_zero_of_quadrants (Φ.meas hx) int ((Φ.meas hy).prodMk (Φ.meas hz)) (fun a b => ?_) hF int'
  have sa := ev_step hy a
  have sb := ev_step hz b
  have h₁ := inf a b
  have h₂ := sup a b
  have h₃ := hy0 a
  have h₄ := hz0 b
  rw [(sa.inf sb).inner_ind_eq_setIntegral hx] at h₁
  rw [(sa.sup sb).inner_ind_eq_setIntegral hx] at h₂
  rw [sa.inner_ind_eq_setIntegral hx] at h₃
  rw [sb.inner_ind_eq_setIntegral hx] at h₄
  have modular := Measure.restrict_union_add_inter (μ := ν) (g ⁻¹' Ici a) sb.meas
  have := congrArg (fun m => ∫ ω, f ω ∂m) modular
  simp only [integral_add_measure int.integrableOn int.integrableOn] at this
  change ∫ ω in g ⁻¹' Ici a ∩ h ⁻¹' Ici b, f ω ∂ν = 0
  linarith

theorem sqOn_eq (hx : Φ.Rep f x) (hy : Φ.Rep g y) (a : ℝ) : sqOn x y a = ∫ ω in g ⁻¹' Ici a, f ω ^ 2 ∂ν := by
  rw [sqOn, jointLaw_eq_map hx hy, setIntegral_map (MeasurableSet.univ.prod measurableSet_Ici) (by fun_prop)
    ((Φ.meas hx).prodMk (Φ.meas hy)).aemeasurable]
  simp [mk_preimage_prod]

theorem sqOn_smul (hx : Φ.Rep f x) (hy : Φ.Rep g y) (c : ℝ≥0) (a : ℝ) : sqOn (c • x) y a = c ^ 2 * sqOn x y a := by
  simp only [sqOn_eq (Φ.smul c hx) hy, sqOn_eq hx hy, mul_pow, integral_const_mul]

theorem sqOn_box (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ)
    (h0 : ∫ ω in h ⁻¹' Ici a, f ω * g ω ∂ν = 0) : sqOn (x ⊞₂ y) z a = sqOn x z a + sqOn y z a := by
  have i₁ := (Φ.memLp hx).integrable_sq.integrableOn (s := h ⁻¹' Ici a)
  have i₂ := (Φ.memLp hy).integrable_sq.integrableOn (s := h ⁻¹' Ici a)
  have i₃ : Integrable (fun ω => 2 * (f ω * g ω)) ν := ((Φ.memLp hx).integrable_mul (Φ.memLp hy)).const_mul 2
  have i₄ : IntegrableOn (fun ω => f ω ^ 2 + g ω ^ 2) (h ⁻¹' Ici a) ν := i₁.add i₂
  have e : ∀ ω, (f ω + g ω) ^ 2 = f ω ^ 2 + g ω ^ 2 + 2 * (f ω * g ω) := fun ω => by ring
  simp only [sqOn_eq (Φ.add hx hy) hz, sqOn_eq hx hz, sqOn_eq hy hz, e]
  rw [integral_add i₄ i₃.integrableOn, integral_add i₁ i₂, integral_const_mul, h0, mul_zero, add_zero]

theorem abs_sqrt_sqOn_sub_le (hx : Φ.Rep f x) (hy : Φ.Rep g y) (hz : Φ.Rep h z) (a : ℝ) :
    |√(sqOn x z a) - √(sqOn y z a)| ≤ dist x y := by
  have hA : MeasurableSet (h ⁻¹' Ici a) := Φ.meas hz measurableSet_Ici
  have cut : ∀ {f x}, Φ.Rep f x → ∃ u, Φ.Rep ((h ⁻¹' Ici a).indicator f) u ∧ √(sqOn x z a) = nrm u := fun hx => by
    obtain ⟨u, hu⟩ := Φ.ex ((Φ.meas hx).indicator hA) ((Φ.memLp hx).indicator hA)
    refine ⟨u, hu, ?_⟩
    rw [← Real.sqrt_sq (nrm_nonneg u), nrm_sq hu, sqOn_eq hx hz, ← integral_indicator hA]
    simp only [sq, ← indicator_mul_left, ← indicator_mul_right, indicator_indicator, inter_self]
  obtain ⟨u, hu, eu⟩ := cut hx
  obtain ⟨v, hv, ev⟩ := cut hy
  rw [eu, ev]
  refine (abs_dist_sub_le u v 0).trans ((sq_le_sq₀ dist_nonneg dist_nonneg).1 ?_)
  rw [dist_sq hu hv, dist_sq hx hy]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => sq_nonneg _) ((Φ.memLp hx).sub (Φ.memLp hy)).integrable_sq
    (ae_of_all _ fun ω => ?_)
  by_cases hω : ω ∈ h ⁻¹' Ici a
  · simp only [indicator_of_mem hω, le_refl]
  · simpa only [indicator_of_notMem hω, sub_self, zero_pow two_ne_zero] using sq_nonneg _

theorem integral_sq_mul (hx : Φ.Rep f x) (hy : Φ.Rep g y) {c : ℝ} (hc : ∀ a, sqOn x y a = val (y.step a) * c)
    {F : ℝ → ℝ} (hF : Measurable F) (i₁ : Integrable (fun ω => f ω ^ 2 * F (g ω)) ν)
    (i₂ : Integrable (fun ω => F (g ω)) ν) : ∫ ω, f ω ^ 2 * F (g ω) ∂ν = c * ∫ ω, F (g ω) ∂ν := by
  have int := (Φ.memLp hx).integrable_sq
  have := integral_mul_eq_zero_of_quadrants (f := fun ω => f ω ^ 2 - c) (G := fun ω => (g ω, g ω))
    (((Φ.meas hx).pow_const 2).sub_const c) (int.sub (integrable_const c)) ((Φ.meas hy).prodMk (Φ.meas hy))
    (fun a b => ?_) (hF.comp measurable_fst) (by simp only [sub_mul]; exact i₁.sub (i₂.const_mul c))
  · simp only [sub_mul, Function.comp_apply] at this
    rwa [integral_sub i₁ (i₂.const_mul c), integral_const_mul, sub_eq_zero] at this
  · rw [mk_preimage_prod, ← preimage_inter, Ici_inter_Ici,
      integral_sub int.integrableOn (integrable_const c).integrableOn, ← sqOn_eq hx hy, hc, setIntegral_const,
      val_step hy, smul_eq_mul, sub_self]

end AbcFoundations.Fil.Flat
