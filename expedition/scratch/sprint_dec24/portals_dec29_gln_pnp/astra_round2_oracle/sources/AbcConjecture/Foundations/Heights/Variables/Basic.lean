module

public import AbcConjecture.Foundations.Heights.Variables.Defs
import AbcConjecture.Foundations.Heights.ProductLaws.BoxLaw

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators
set_option linter.unusedSectionVars false

namespace AbcFoundations.Heights

theorem loc_measurable {α : Type} [MeasurableSpace α] {f : NameSampleSpace → α} (h : Loc f) : Measurable f := by
  obtain ⟨I, hI⟩ := h
  have : Nonempty α := ⟨f fun _ => 0⟩
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 hI
  exact Measurable.of_discrete.comp (Measurable.of_eval fun n => measurable_pi_apply n.1)

private theorem loc_eval (n : Name) : Loc fun ω : NameSampleSpace => ω n :=
  ⟨{n}, fun _ _ h => h n (by simp)⟩

theorem measurable_g (g : GG) : Measurable (g.1 : NameSampleSpace → NameSampleSpace) :=
  Measurable.of_eval fun n => loc_measurable ((loc_eval n).variableMap₅ g⁻¹)

theorem prob_map_group_eq (g : GG) : UniformNameMeasure.map g.1 = UniformNameMeasure := by
  refine Measure.eq_infinitePi _ fun s t ht => ?_
  have hl : Loc fun ω : NameSampleSpace => ω ∈ (s : Set Name).pi t :=
    ⟨s, fun ω ω' h => propext (forall₂_congr fun n hn => by rw [h n hn])⟩
  have hm : MeasurableSet ((s : Set Name).pi t) := MeasurableSet.pi s.countable_toSet fun n _ => ht n
  have h : UniformNameMeasure.real (g.1 ⁻¹' (s : Set Name).pi t) = UniformNameMeasure.real ((s : Set Name).pi t) := JetTheory.prob_renameVar g⁻¹ hl
  rw [Measure.map_apply (measurable_g g) hm,
    (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).1 h]
  exact Measure.infinitePi_pi _ fun n _ => ht n

instance (z : ℝ) : IsProbabilityMeasure (boxLaw z) := ProductLaws.boxLaw_prob z

section TV
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]
theorem totalVariation_nonneg (p q : Measure α) : 0 ≤ tv p q := Real.iSup_nonneg fun _ => abs_nonneg _
theorem totalVariation_comm (p q : Measure α) : tv p q = tv q p := by simp only [tv, abs_sub_comm]
@[simp] theorem totalVariation_self (p : Measure α) : tv p p = 0 := by simp [tv]
variable (p q r : Measure α) [IsProbabilityMeasure p] [IsProbabilityMeasure q] [IsProbabilityMeasure r]
theorem abs_sub_le_totalVariation (A : Set α) : |p.real A - q.real A| ≤ tv p q := by
  refine le_ciSup (f := fun A : Set α => |p.real A - q.real A|) ⟨1, ?_⟩ A
  rintro _ ⟨A, rfl⟩
  have h₁ : p.real A ≤ 1 := measureReal_le_one
  have h₂ : q.real A ≤ 1 := measureReal_le_one
  have h₃ : 0 ≤ p.real A := measureReal_nonneg
  have h₄ : 0 ≤ q.real A := measureReal_nonneg
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
theorem totalVariation_triangle : tv p r ≤ tv p q + tv q r :=
  ciSup_le fun A => (abs_sub_le _ _ _).trans (add_le_add (abs_sub_le_totalVariation p q A) (abs_sub_le_totalVariation q r A))
theorem totalVariation_map_le (f : α → β) : tv (p.map f) (q.map f) ≤ tv p q := by
  refine ciSup_le fun A => ?_
  rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete,
    map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  exact abs_sub_le_totalVariation p q _

private theorem le_add_totalVariation (A : Set α) : p A ≤ q A + ENNReal.ofReal (tv p q) := by
  have h := (abs_sub_le_iff.1 (abs_sub_le_totalVariation p q A)).1
  rw [sub_le_iff_le_add'] at h
  have h₂ := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_add measureReal_nonneg (totalVariation_nonneg p q), ofReal_measureReal, ofReal_measureReal] at h₂

private theorem prod_real_le (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q']
    {A : Set (α × β)} (hA : MeasurableSet A) : (p.prod p').real A ≤ (q.prod q').real A + (tv p q + tv p' q') := by
  have h₁ : (p.prod p') A ≤ (q.prod p') A + ENNReal.ofReal (tv p q) := by
    rw [Measure.prod_apply_symm hA, Measure.prod_apply_symm hA]
    refine (lintegral_mono fun y => le_add_totalVariation p q _).trans ?_
    rw [lintegral_add_right _ measurable_const]
    simp
  have h₂ : (q.prod p') A ≤ (q.prod q') A + ENNReal.ofReal (tv p' q') := by
    rw [Measure.prod_apply hA, Measure.prod_apply hA]
    refine (lintegral_mono fun x => le_add_totalVariation p' q' _).trans ?_
    rw [lintegral_add_right _ measurable_const]
    simp
  have h₃ := ENNReal.toReal_mono (by finiteness) (h₁.trans (add_le_add h₂ le_rfl))
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal (totalVariation_nonneg _ _), ENNReal.toReal_ofReal (totalVariation_nonneg _ _)] at h₃
  simp only [measureReal_def]
  linarith

theorem totalVariation_prod_le [Countable β] (p' q' : Measure β) [IsProbabilityMeasure p'] [IsProbabilityMeasure q'] :
    tv (p.prod p') (q.prod q') ≤ tv p q + tv p' q' := by
  refine ciSup_le fun A => ?_
  have hA : MeasurableSet A := by
    have e : A = ⋃ y, ((fun x => (x, y)) ⁻¹' A) ×ˢ {y} := by
      ext ⟨x, y⟩
      simp
    rw [e]
    exact MeasurableSet.iUnion fun y => MeasurableSet.of_discrete.prod MeasurableSet.of_discrete
  have h₁ := prod_real_le p q p' q' hA
  have h₂ := prod_real_le q p q' p' hA
  rw [totalVariation_comm q p, totalVariation_comm q' p'] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩

theorem totalVariation_pi_le [Countable α] {σ : Type} [Fintype σ] (μ ν : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)] : tv (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, tv (μ a) (ν a) := by
  revert μ ν
  refine Fintype.induction_empty_option (P := fun σ _ => ∀ (μ ν : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    [∀ a, IsProbabilityMeasure (ν a)], tv (Measure.pi μ) (Measure.pi ν) ≤ ∑ a, tv (μ a) (ν a)) ?_ ?_ ?_ σ
  · intro σ τ _ e ih μ ν _ _
    let : Fintype σ := Fintype.ofEquiv τ e.symm
    have h := totalVariation_map_le (Measure.pi fun a => μ (e a)) (Measure.pi fun a => ν (e a))
      fun x b => x (e.symm.toEmbedding b)
    rw [ProductLaws.pi_map_comp, ProductLaws.pi_map_comp] at h
    simp only [Equiv.coe_toEmbedding, Equiv.apply_symm_apply] at h
    exact h.trans ((ih _ _).trans_eq (e.sum_comp fun b => tv (μ b) (ν b)))
  · intro μ ν _ _
    simp [Subsingleton.elim μ ν]
  · intro σ _ ih μ ν _ _
    have e : ∀ ρ : Option σ → Measure α, ρ = fun o => o.elim (ρ none) fun a => ρ (some a) :=
      fun ρ => funext fun o => by cases o <;> rfl
    have h := totalVariation_map_le ((μ none).prod (Measure.pi fun a => μ (some a)))
      ((ν none).prod (Measure.pi fun a => ν (some a))) fun c (o : Option σ) => o.elim c.1 c.2
    rw [ProductLaws.prod_map_optionElim, ProductLaws.prod_map_optionElim, ← e, ← e] at h
    rw [Fintype.sum_option]
    exact h.trans ((totalVariation_prod_le _ _ _ _).trans (add_le_add le_rfl (ih _ _)))

theorem totalVariation_le_prob_ne {f g : NameSampleSpace → α} (hf : Loc f) (hg : Loc g) :
    tv (UniformNameMeasure.map f) (UniformNameMeasure.map g) ≤ UniformNameMeasure.real {ω | f ω ≠ g ω} := by
  have key : ∀ (f g : NameSampleSpace → α) (A : Set α), UniformNameMeasure.real (f ⁻¹' A) ≤ UniformNameMeasure.real (g ⁻¹' A) + UniformNameMeasure.real {ω | f ω ≠ g ω} := by
    intro f g A
    refine (measureReal_mono fun ω hω => ?_).trans (measureReal_union_le _ _)
    by_cases h : f ω = g ω
    · exact Or.inl (show g ω ∈ A from h ▸ hω)
    · exact Or.inr h
  refine ciSup_le fun A => ?_
  rw [map_measureReal_apply (loc_measurable hf) MeasurableSet.of_discrete,
    map_measureReal_apply (loc_measurable hg) MeasurableSet.of_discrete]
  have h₁ := key f g A
  have h₂ := key g f A
  simp only [ne_comm (a := g _)] at h₂
  exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
end TV

theorem tuple_measurable {σ : Type} {Z : σ → NameSampleSpace → ℤ} (h : ∀ α, Loc (Z α)) : Measurable fun ω α => Z α ω :=
  Measurable.of_eval fun α => loc_measurable (h α)

theorem tuple_ne_le {σ : Type} [Fintype σ] (Z Z' : σ → NameSampleSpace → ℤ) :
    UniformNameMeasure.real {ω | (fun α => Z α ω) ≠ fun α => Z' α ω} ≤ ∑ α, UniformNameMeasure.real {ω | Z α ω ≠ Z' α ω} := by
  refine (measureReal_mono fun ω hω => ?_).trans (measureReal_iUnion_fintype_le _)
  exact Set.mem_iUnion.2 (Function.ne_iff.1 hω)

theorem indepFun_of_indep {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α]
    [DiscreteMeasurableSpace β] [Countable α] [Countable β] {f : NameSampleSpace → α} {g : NameSampleSpace → β} (h : Indep f g) :
    ProbabilityTheory.IndepFun f g UniformNameMeasure := by
  have hf := loc_measurable h.1
  have hg := loc_measurable h.2.1
  rw [ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map hf.aemeasurable hg.aemeasurable]
  refine Measure.ext_of_singleton fun c => ?_
  rw [← measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _), ← Set.singleton_prod_singleton,
    measureReal_prod_prod, map_measureReal_apply (hf.prodMk hg) MeasurableSet.of_discrete,
    map_measureReal_apply hf MeasurableSet.of_discrete, map_measureReal_apply hg MeasurableSet.of_discrete]
  exact h.2.2 c.1 c.2

open Classical in
private theorem map_eq_pi_boxLaw {τ : Type} [Fintype τ] {w : τ → ℝ} {E : NameSampleSpace → ∀ β, ProductLaws.box (w β)} (hE : Unif E) :
    UniformNameMeasure.map (fun ω β => (E ω β : ℤ)) = Measure.pi fun β => boxLaw (w β) := by
  have hm : Measurable fun ω β => (E ω β : ℤ) := loc_measurable (hE.1.comp fun x β => (x β : ℤ))
  refine Measure.ext_of_singleton fun x => ?_
  rw [Measure.map_apply hm MeasurableSet.of_discrete, Measure.pi_singleton]
  simp only [ProductLaws.boxLaw_singleton]
  by_cases hx : ∀ β, x β ∈ ProductLaws.box (w β)
  · have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = {ω | E ω = fun β => ⟨x β, hx β⟩} := by
      ext ω
      simp [funext_iff, Subtype.ext_iff]
    have h : UniformNameMeasure.real {ω | E ω = fun β => ⟨x β, hx β⟩} = _ := hE.2 _
    rw [e, ← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (ENNReal.prod_ne_top fun β _ => by
      simp [hx β, Finset.ne_empty_of_mem (hx β)]), ← measureReal_def, h]
    simp [hx, ENNReal.toReal_prod]
  · obtain ⟨β, hβ⟩ := not_forall.1 hx
    have e : (fun ω β => (E ω β : ℤ)) ⁻¹' {x} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω => hβ (congrFun hω β ▸ (E ω β).2)
    rw [e, measure_empty, Finset.prod_eq_zero (Finset.mem_univ β) (by simp [hβ])]

private theorem exists_fresh_box {σ τ : Type} [Fintype σ] [Fintype τ] {Z : NameSampleSpace → σ → ℤ} (h : Loc Z) (w : τ → ℝ) :
    ∃ W : τ → NameSampleSpace → ℤ, (∀ β, Loc (W β)) ∧ (UniformNameMeasure.map (fun ω β => W β ω) = Measure.pi fun β => boxLaw (w β)) ∧
      ProbabilityTheory.IndepFun (fun ω β => W β ω) Z UniformNameMeasure := by
  classical
  have : Nonempty (∀ β, ProductLaws.box (w β)) := ⟨fun β => ⟨0, ProductLaws.zero_mem_box _⟩⟩
  obtain ⟨E, hE, hi⟩ := JetTheory.exists_indep (∀ β, ProductLaws.box (w β)) h
  refine ⟨fun β ω => E ω β, fun β => hE.1.comp fun x => (x β : ℤ), map_eq_pi_boxLaw hE, indepFun_of_indep ?_⟩
  exact hi.mono (fun ω ω' e => by simp only [e]) fun _ _ e => e

theorem exists_smul_near_totalVariation {α : Type} [MeasurableSpace α] [DiscreteMeasurableSpace α] {f f' : NameSampleSpace → α} (h : Loc f)
    (h' : Loc f') : ∃ g : GG, UniformNameMeasure.real {ω | variableMap₂ g f ω ≠ f' ω} ≤ tv (UniformNameMeasure.map f) (UniformNameMeasure.map f') := by
  obtain ⟨I, hI⟩ := h.pair h'
  have d : DependsOn f (I : Set Name) := fun _ _ e => congrArg Prod.fst (hI e)
  have d' : DependsOn f' (I : Set Name) := fun _ _ e => congrArg Prod.snd (hI e)
  obtain ⟨g, -, hg⟩ := JetTheory.conj_near d d' (ε := tv (UniformNameMeasure.map f) (UniformNameMeasure.map f')) fun A => by
    have := abs_sub_le_totalVariation (UniformNameMeasure.map f) (UniformNameMeasure.map f') A
    rw [map_measureReal_apply (loc_measurable h) MeasurableSet.of_discrete,
      map_measureReal_apply (loc_measurable h') MeasurableSet.of_discrete] at this
    exact (le_abs_self _).trans this
  exact ⟨g, hg⟩

namespace Regime
variable {R : Regime} {σ τ : Type} [Fintype σ] [Fintype τ]

theorem tendsto_J : Tendsto R.J (R.U : Filter ℕ) atTop := R.hJ.mono_left R.hU
theorem tendsto_lim {f : ℕ → ℝ} {C : ℝ} (h : ∀ᶠ i in (R.U : Filter ℕ), |f i| ≤ C) :
    Tendsto f (R.U : Filter ℕ) (𝓝 (R.lim f)) := by
  obtain ⟨x, -, hx⟩ := (isCompact_Icc (a := -C) (b := C)).ultrafilter_le_nhds (R.U.map f)
    (le_principal_iff.2 (h.mono fun i hi => abs_le.1 hi))
  exact tendsto_nhds_limUnder ⟨x, hx⟩
theorem lim_eq {f : ℕ → ℝ} {x : ℝ} (h : Tendsto f (R.U : Filter ℕ) (𝓝 x)) : R.lim f = x := h.limUnder_eq

private theorem tendsto_sz {z : ℕ → ℝ} {c : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i)
    (h1 : ∀ᶠ i in (R.U : Filter ℕ), z i ≤ c * R.J i) :
    Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.sz z)) ∧ 0 ≤ R.sz z ∧ R.sz z ≤ c := by
  have hb : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i / R.J i ∧ z i / R.J i ≤ c := by
    filter_upwards [h0, h1, tendsto_J.eventually_gt_atTop 0] with i a b hJ
    exact ⟨div_nonneg a hJ.le, (div_le_iff₀ hJ).2 b⟩
  have ht : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.sz z)) :=
    tendsto_lim (C := c) (hb.mono fun i hi => (abs_of_nonneg hi.1).trans_le hi.2)
  exact ⟨ht, ge_of_tendsto ht (hb.mono fun _ hi => hi.1), le_of_tendsto ht (hb.mono fun _ hi => hi.2)⟩

theorem IsSize.nonneg {z} (h : R.IsSize z) : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ z i :=
  h.1.mono fun _ hi => (sq_nonneg _).trans hi
theorem IsSize.tendsto {z} (h : R.IsSize z) : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 (R.sz z)) :=
  (tendsto_sz h.nonneg h.2.choose_spec.2).1
theorem IsSize.sz_nonneg {z} (h : R.IsSize z) : 0 ≤ R.sz z ∧ R.sz z < 2 :=
  ⟨(tendsto_sz h.nonneg h.2.choose_spec.2).2.1,
    (tendsto_sz h.nonneg h.2.choose_spec.2).2.2.trans_lt h.2.choose_spec.1⟩
theorem isSize_of_tendsto {z : ℕ → ℝ} {t : ℝ} (h0 : ∀ᶠ i in (R.U : Filter ℕ), R.LogScaleSq i ≤ z i) (ht : t < 2)
    (h : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) : R.IsSize z ∧ R.sz z = t := by
  refine ⟨⟨h0, (t + 2) / 2, by linarith, ?_⟩, lim_eq h⟩
  filter_upwards [h.eventually (gt_mem_nhds (show t < (t + 2) / 2 by linarith)), tendsto_J.eventually_gt_atTop 0]
    with i hi hJ
  exact ((div_lt_iff₀ hJ).1 hi).le

private theorem Exp.exists_nonneg {u : IntegerSeq} (h : R.Exp u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in (R.U : Filter ℕ), (|u i| : ℝ) ≤ Real.exp (C * R.J i) := by
  obtain ⟨C, hC⟩ := h
  refine ⟨|C|, abs_nonneg C, ?_⟩
  filter_upwards [hC, tendsto_J.eventually_ge_atTop 0] with i hi hJ
  exact hi.trans (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self C) hJ))

theorem Exp.tendsto_log {u : ℕ → ℕ} (h : R.Exp (cst u)) : Tendsto (fun i => Real.log (u i) / R.J i)
    (R.U : Filter ℕ) (𝓝 (R.sz fun i => Real.log (u i))) ∧ 0 ≤ R.sz fun i => Real.log (u i) := by
  obtain ⟨C, hC0, hC⟩ := h.exists_nonneg
  have hb : ∀ᶠ i in (R.U : Filter ℕ), Real.log (u i) ≤ C * R.J i := by
    filter_upwards [hC, tendsto_J.eventually_ge_atTop 0] with i hi hJ
    rcases (u i).eq_zero_or_pos with h0 | h0
    · simpa [h0] using mul_nonneg hC0 hJ
    · rw [Real.log_le_iff_le_exp (by exact_mod_cast h0)]
      simpa using hi
  have := tendsto_sz (Eventually.of_forall fun i => Real.log_natCast_nonneg (u i)) hb
  exact ⟨this.1, this.2.1⟩
theorem Exp.add {u v : IntegerSeq} (h : R.Exp u) (h' : R.Exp v) : R.Exp (u + v) := by
  obtain ⟨C, hC0, hC⟩ := h.exists_nonneg
  obtain ⟨D, hD0, hD⟩ := h'.exists_nonneg
  refine ⟨C + D + 1, ?_⟩
  filter_upwards [hC, hD, tendsto_J.eventually_ge_atTop 1] with i hu hv hJ
  have h₁ : Real.exp (C * R.J i) ≤ Real.exp ((C + D) * R.J i) := by gcongr; linarith
  have h₂ : Real.exp (D * R.J i) ≤ Real.exp ((C + D) * R.J i) := by gcongr; linarith
  have h₃ : 2 ≤ Real.exp (R.J i) := by linarith [Real.add_one_le_exp (R.J i)]
  have h₄ := abs_add_le (u i : ℝ) (v i)
  rw [Pi.add_apply, Int.cast_add, add_mul, one_mul, Real.exp_add]
  nlinarith [Real.exp_pos ((C + D) * R.J i)]
theorem Exp.mul {u v : IntegerSeq} (h : R.Exp u) (h' : R.Exp v) : R.Exp (u * v) := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨D, hD⟩ := h'
  refine ⟨C + D, ?_⟩
  filter_upwards [hC, hD] with i hu hv
  rw [Pi.mul_apply, Int.cast_mul, abs_mul, add_mul, Real.exp_add]
  gcongr
theorem Exp.neg {u : IntegerSeq} (h : R.Exp u) : R.Exp (-u) := by
  obtain ⟨C, hC⟩ := h
  exact ⟨C, hC.mono fun i hi => by simpa using hi⟩
theorem exp_const (c : ℤ) : R.Exp fun _ => c := by
  refine ⟨1, ?_⟩
  filter_upwards [tendsto_J.eventually_ge_atTop |(c : ℝ)|] with i hi
  rw [one_mul]
  linarith [Real.add_one_le_exp (R.J i)]

theorem negligible_zero₂ : R.IsNegligible₂ fun _ => 0 := isBigO_zero _ _
theorem IsNegligible₂.add {δ δ' : ℕ → ℝ} (h : R.IsNegligible₂ δ) (h' : R.IsNegligible₂ δ') : R.IsNegligible₂ fun i => δ i + δ' i := IsBigO.add h h'
theorem IsNegligible₂.const_mul {δ : ℕ → ℝ} (h : R.IsNegligible₂ δ) (c : ℝ) : R.IsNegligible₂ fun i => c * δ i := IsBigO.const_mul_left h c
theorem IsNegligible₂.sum {δ : σ → ℕ → ℝ} (h : ∀ α, R.IsNegligible₂ (δ α)) : R.IsNegligible₂ fun i => ∑ α, δ α i :=
  IsBigO.fun_sum fun α _ => h α
theorem IsNegligible₂.mono' {δ δ' : ℕ → ℝ} (h : R.IsNegligible₂ δ') (h0 : ∀ᶠ i in (R.U : Filter ℕ), 0 ≤ δ i)
    (hle : ∀ᶠ i in (R.U : Filter ℕ), δ i ≤ δ' i) : R.IsNegligible₂ δ := by
  refine (IsBigO.of_norm_eventuallyLE ?_).trans h
  filter_upwards [h0, hle] with i a b
  exact (Real.norm_of_nonneg a).trans_le b
theorem IsNegligible₂.mono {δ δ' : ℕ → ℝ} (h : R.IsNegligible₂ δ') (h0 : ∀ i, 0 ≤ δ i) (hle : ∀ i, δ i ≤ δ' i) : R.IsNegligible₂ δ :=
  h.mono' (Eventually.of_forall h0) (Eventually.of_forall hle)
theorem IsNegligible₂.congr' {δ δ' : ℕ → ℝ} (h : R.IsNegligible₂ δ) (e : ∀ᶠ i in (R.U : Filter ℕ), δ i = δ' i) : R.IsNegligible₂ δ' :=
  IsBigO.congr' h e EventuallyEq.rfl

theorem AlmostEqual.refl (Z : IntVariableSeq) : R.AlmostEqual Z Z := by simpa [AlmostEqual] using negligible_zero₂
theorem AlmostEqual.symm {Z Z'} (h : R.AlmostEqual Z Z') : R.AlmostEqual Z' Z := by simpa only [AlmostEqual, ne_comm] using h
theorem AlmostEqual.comp {Z Z' : σ → IntVariableSeq} (h : ∀ α, R.AlmostEqual (Z α) (Z' α)) (f : ℕ → (σ → ℤ) → ℤ) :
    R.AlmostEqual (fun i ω => f i fun α => Z α i ω) fun i ω => f i fun α => Z' α i ω :=
  (IsNegligible₂.sum h).mono (fun _ => measureReal_nonneg) fun i =>
    le_trans (measureReal_mono fun _ hω hc => hω (congrArg (f i) hc)) (tuple_ne_le (Z · i) (Z' · i))

theorem SameLaw.symm {Z Z' : σ → IntVariableSeq} (h : R.SameLaw Z Z') : R.SameLaw Z' Z :=
  IsNegligible₂.congr' h (Eventually.of_forall fun _ => totalVariation_comm _ _)
theorem sameLaw_of_forall_aeq {Z Z' : σ → IntVariableSeq} (l : ∀ α i, Loc (Z α i)) (l' : ∀ α i, Loc (Z' α i))
    (h : ∀ α, R.AlmostEqual (Z α) (Z' α)) : R.SameLaw Z Z' :=
  (IsNegligible₂.sum h).mono (fun _ => totalVariation_nonneg _ _) fun i =>
    (totalVariation_le_prob_ne (JetTheory.Loc.pi (l · i)) (JetTheory.Loc.pi (l' · i))).trans (tuple_ne_le (Z · i) (Z' · i))
theorem sameLaw_smul {Z : σ → IntVariableSeq} (l : ∀ α i, Loc (Z α i)) (g : GroupSeq) : R.SameLaw (fun α => g • Z α) Z := by
  refine negligible_zero₂.congr' (Eventually.of_forall fun i => ?_)
  have h := Measure.map_map (μ := UniformNameMeasure) (tuple_measurable (l · i)) (measurable_g (g i)⁻¹)
  rw [prob_map_group_eq] at h
  rw [h]
  exact (totalVariation_self _).symm

theorem Config.of_sameLaw {Z Z' : σ → IntVariableSeq} {z} (h : R.Config Z z) (l' : ∀ α i, Loc (Z' α i))
    (hl : R.SameLaw Z Z') : R.Config Z' z :=
  ⟨l', h.2.1, (IsNegligible₂.add hl.symm h.2.2).mono (fun _ => totalVariation_nonneg _ _) fun _ => totalVariation_triangle _ _ _⟩
theorem Config.sameLaw {Z Z' : σ → IntVariableSeq} {z} (h : R.Config Z z) (h' : R.Config Z' z) : R.SameLaw Z Z' :=
  (IsNegligible₂.add h.2.2 h'.2.2).mono (fun _ => totalVariation_nonneg _ _) fun _ =>
    (totalVariation_triangle _ _ _).trans_eq (congrArg _ (totalVariation_comm _ _))
theorem Config.smul {Z : σ → IntVariableSeq} {z} (h : R.Config Z z) (g : GroupSeq) : R.Config (fun α => g • Z α) z :=
  h.of_sameLaw (fun α i => (h.1 α i).variableMap₅ (g i)) (sameLaw_smul h.1 g).symm

theorem Config.negligible_map_config {Z : σ → IntVariableSeq} {z} (h : R.Config Z z) {β : Type} [MeasurableSpace β]
    [DiscreteMeasurableSpace β] (F : ℕ → (σ → ℤ) → β) :
    R.IsNegligible₂ fun i => tv (UniformNameMeasure.map fun ω => F i fun α => Z α i ω) ((Measure.pi fun α => boxLaw (z α i)).map (F i)) := by
  refine IsNegligible₂.mono h.2.2 (fun _ => totalVariation_nonneg _ _) fun i => ?_
  have := totalVariation_map_le (UniformNameMeasure.map fun ω α => Z α i ω) (Measure.pi fun α => boxLaw (z α i)) (F i)
  rwa [Measure.map_map Measurable.of_discrete (tuple_measurable (h.1 · i))] at this

theorem Config.comp {Z : σ → IntVariableSeq} {z} (h : R.Config Z z) (e : τ ↪ σ) : R.Config (Z ∘ e) (z ∘ e) :=
  ⟨fun β => h.1 (e β), fun β => h.2.1 (e β), by
    simpa only [ProductLaws.pi_map_comp, Function.comp_apply] using h.negligible_map_config fun _ x β => x (e β)⟩
theorem Config.hasSize {Z : σ → IntVariableSeq} {z} (h : R.Config Z z) (α : σ) : R.HasSize (Z α) (z α) :=
  h.comp ⟨fun _ : Unit => α, fun _ _ _ => rfl⟩

theorem HasSize.negligible_law_boxLaw {Z z} (h : R.HasSize Z z) : R.IsNegligible₂ fun i => tv (UniformNameMeasure.map (Z i)) (boxLaw (z i)) := by
  simpa only [ProductLaws.pi_unit_map] using Config.negligible_map_config h fun _ x => x ()

theorem hasSize_of_law {Z : IntVariableSeq} {z} (l : ∀ i, Loc (Z i)) (hz : R.IsSize z)
    (h : R.IsNegligible₂ fun i => tv (UniformNameMeasure.map (Z i)) (boxLaw (z i))) : R.HasSize Z z := by
  refine ⟨fun _ => l, fun _ => hz, h.mono (fun _ => totalVariation_nonneg _ _) fun i => ?_⟩
  have := totalVariation_map_le (UniformNameMeasure.map (Z i)) (boxLaw (z i)) fun x (_ : Unit) => x
  rwa [Measure.map_map Measurable.of_discrete (loc_measurable (l i)), ProductLaws.map_const_unit] at this

theorem HasSize.below {Z z} (h : R.HasSize Z z) : R.Below Z fun i => Real.exp (z i) := by
  refine h.negligible_law_boxLaw.mono (fun _ => measureReal_nonneg) fun i => ?_
  have := abs_sub_le_totalVariation (UniformNameMeasure.map (Z i)) (boxLaw (z i)) {x | Real.exp (z i) < |(x : ℝ)|}
  rw [map_measureReal_apply (loc_measurable (h.1 () i)) MeasurableSet.of_discrete, measureReal_def (boxLaw _),
    ProductLaws.boxLaw_outside, ENNReal.toReal_zero, sub_zero] at this
  exact (le_abs_self _).trans this

theorem Config.nInd {Z : σ → IntVariableSeq} {z} (h : R.Config Z z) (α : σ) (e : τ → σ) (he : ∀ β, e β ≠ α) :
    R.NearlyIndependent (Z α) (Z ∘ e) := by
  have h₀ := h.negligible_map_config fun _ x => (x α, fun β => x (e β))
  have h₁ := h.negligible_map_config fun _ x => x α
  have h₂ := h.negligible_map_config fun _ x β => x (e β)
  refine (h₀.add (h₁.add h₂)).mono (fun _ => totalVariation_nonneg _ _) fun i => (totalVariation_triangle _ _ _).trans (add_le_add le_rfl ?_)
  rw [ProductLaws.pi_map_pair _ α e he, totalVariation_comm]
  exact totalVariation_prod_le _ _ _ _
theorem NearlyIndependent.comp {Z : IntVariableSeq} {V : σ → IntVariableSeq} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i)) (h : R.NearlyIndependent Z V)
    (f : τ → ℕ → (σ → ℤ) → ℤ) : R.NearlyIndependent Z fun β i ω => f β i fun α => V α i ω := by
  refine IsNegligible₂.mono h (fun _ => totalVariation_nonneg _ _) fun i => ?_
  have := totalVariation_map_le (UniformNameMeasure.map fun ω => (Z i ω, fun α => V α i ω)) ((UniformNameMeasure.map (Z i)).prod (UniformNameMeasure.map fun ω α => V α i ω))
    (Prod.map id fun x β => f β i x)
  rwa [Measure.map_map Measurable.of_discrete ((loc_measurable (l i)).prodMk (tuple_measurable (l' · i))),
    ← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id,
    Measure.map_map Measurable.of_discrete (tuple_measurable (l' · i))] at this
theorem nInd_of_indepFun {Z : IntVariableSeq} {V : σ → IntVariableSeq} (l : ∀ i, Loc (Z i)) (l' : ∀ α i, Loc (V α i))
    (h : ∀ i, ProbabilityTheory.IndepFun (Z i) (fun ω α => V α i ω) UniformNameMeasure) : R.NearlyIndependent Z V := by
  refine negligible_zero₂.congr' (Eventually.of_forall fun i => ?_)
  rw [(ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map (loc_measurable (l i)).aemeasurable
    (tuple_measurable (l' · i)).aemeasurable).1 (h i), totalVariation_self]
theorem Config.option {V : σ → IntVariableSeq} {v} (h : R.Config V v) {Z z} (hZ : R.HasSize Z z) (hi : R.NearlyIndependent Z V) :
    R.Config (fun o : Option σ => o.elim Z V) fun o => o.elim z v := by
  refine ⟨?_, ?_, (IsNegligible₂.add hi (hZ.negligible_law_boxLaw.add h.2.2)).mono (fun _ => totalVariation_nonneg _ _) fun i => ?_⟩
  · rintro (_ | α)
    exacts [hZ.1 (), h.1 α]
  · rintro (_ | α)
    exacts [hZ.2.1 (), h.2.1 α]
  have h₁ := totalVariation_map_le (UniformNameMeasure.map fun ω => (Z i ω, fun α => V α i ω))
    ((boxLaw (z i)).prod (Measure.pi fun α => boxLaw (v α i))) fun c (o : Option σ) => o.elim c.1 c.2
  rw [Measure.map_map Measurable.of_discrete ((loc_measurable (hZ.1 () i)).prodMk (tuple_measurable (h.1 · i))),
    ProductLaws.prod_map_optionElim] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans ((totalVariation_triangle _ _ _).trans (add_le_add le_rfl (totalVariation_prod_le _ _ _ _))))
  congr 2
  · funext ω o
    cases o <;> rfl
  · funext o
    cases o <;> rfl

theorem match_sameLaw {Z Z' : σ → IntVariableSeq} (h : ∀ α i, Loc (Z α i)) (h' : ∀ α i, Loc (Z' α i))
    (hl : R.SameLaw Z Z') : ∃ g : GroupSeq, ∀ α, R.AlmostEqual (g • Z α) (Z' α) := by
  choose g hg using fun i => exists_smul_near_totalVariation (JetTheory.Loc.pi (h · i)) (JetTheory.Loc.pi (h' · i))
  refine ⟨g, fun α => IsNegligible₂.mono hl (fun _ => measureReal_nonneg) fun i => le_trans ?_ (hg i)⟩
  exact measureReal_mono fun ω hω hc => hω (congrFun hc α)

private theorem fresh_exact {Z : σ → IntVariableSeq} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.IsSize (w β)) :
    ∃ W : τ → IntVariableSeq, R.Config W w ∧ (∀ i, UniformNameMeasure.map (fun ω β => W β i ω) = Measure.pi fun β => boxLaw (w β i)) ∧
      ∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) UniformNameMeasure := by
  choose W hl hlaw hi using fun i => exists_fresh_box (JetTheory.Loc.pi (h · i)) (w · i)
  refine ⟨fun β i => W i β, ⟨fun β i => hl i β, hw, ?_⟩, hlaw, hi⟩
  simpa only [hlaw, totalVariation_self] using negligible_zero₂

theorem fresh {Z : σ → IntVariableSeq} (h : ∀ α i, Loc (Z α i)) {w : ℕ → ℝ} (hw : R.IsSize w) :
    ∃ W : IntVariableSeq, R.HasSize W w ∧ ∀ i, ProbabilityTheory.IndepFun (W i) (fun ω α => Z α i ω) UniformNameMeasure := by
  obtain ⟨W, hW, -, hi⟩ := fresh_exact h (w := fun _ : Unit => w) fun _ => hw
  exact ⟨W (), hW.hasSize (), fun i => (hi i).comp (measurable_pi_apply ()) measurable_id⟩
theorem fresh_config {Z : σ → IntVariableSeq} (h : ∀ α i, Loc (Z α i)) {w : τ → ℕ → ℝ} (hw : ∀ β, R.IsSize (w β)) :
    ∃ W : τ → IntVariableSeq, R.Config W w ∧
      (∀ i, ProbabilityTheory.IndepFun (fun ω β => W β i ω) (fun ω α => Z α i ω) UniformNameMeasure) ∧
      ∀ {ρ : Type} [Fintype ρ] (f : ρ → ℕ → (σ → ℤ) → ℤ) (y : ρ → ℕ → ℝ),
        R.Config (fun γ i ω => f γ i fun α => Z α i ω) y →
        R.Config (Sum.elim (fun γ i ω => f γ i fun α => Z α i ω) W) (Sum.elim y w) := by
  obtain ⟨W, hW, hlaw, hi⟩ := fresh_exact h hw
  refine ⟨W, hW, hi, fun {ρ} _ f y hY => ⟨?_, ?_, hY.2.2.mono (fun _ => totalVariation_nonneg _ _) fun i => ?_⟩⟩
  · rintro (γ | β)
    exacts [hY.1 γ, hW.1 β]
  · rintro (γ | β)
    exacts [hY.2.1 γ, hw β]
  have mY := tuple_measurable (hY.1 · i)
  have mW := tuple_measurable (hW.1 · i)
  have hind : ProbabilityTheory.IndepFun (fun ω γ => f γ i fun α => Z α i ω) (fun ω β => W β i ω) UniformNameMeasure :=
    (hi i).symm.comp (φ := fun x γ => f γ i x) Measurable.of_discrete measurable_id
  have h₁ := totalVariation_map_le (UniformNameMeasure.map fun ω => (fun γ => f γ i fun α => Z α i ω, fun β => W β i ω))
    ((Measure.pi fun γ => boxLaw (y γ i)).prod (Measure.pi fun β => boxLaw (w β i))) fun c => Sum.elim c.1 c.2
  rw [Measure.map_map Measurable.of_discrete (mY.prodMk mW), ProductLaws.prod_map_sumElim,
    (ProbabilityTheory.indepFun_iff_map_prod_eq_prod_map_map mY.aemeasurable mW.aemeasurable).1 hind, hlaw] at h₁
  refine le_trans (le_of_eq ?_) (h₁.trans ((totalVariation_prod_le _ _ _ _).trans_eq (by rw [totalVariation_self, add_zero])))
  congr 2
  · funext ω s
    cases s <;> rfl
  · funext s
    cases s <;> rfl

private def fixLetters (I : Finset Name) : Subgroup GG where
  carrier := {k | ∀ ω, ∀ m ∈ I, k.1 ω m = ω m}
  one_mem' _ _ _ := rfl
  mul_mem' {_ k'} hk hk' ω m hm := (hk (k'.1 ω) m hm).trans (hk' ω m hm)
  inv_mem' {k} hk ω m hm := (hk (k.1.symm ω) m hm).symm.trans (congrFun (k.1.apply_symm_apply ω) m)

theorem IndepGroups.subgroup {ι : Type} {H : ι → Set GroupSeq} (h : IndepGroups H) (a : ι) :
    ∃ K : Subgroup GroupSeq, (K : Set GroupSeq) = H a := by
  obtain ⟨g, I, -, hH⟩ := h
  refine ⟨(Subgroup.pi Set.univ fun i => fixLetters (I a i)).comap (MulAut.conj g⁻¹).toMonoidHom, ?_⟩
  rw [hH]
  ext k
  simp only [SetLike.mem_coe, Subgroup.mem_comap, Subgroup.mem_pi, Set.mem_univ, forall_const, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv]
  rfl
end Regime

end AbcFoundations.Heights
