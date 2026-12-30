module

public import AbcConjecture.Foundations.Heights.Variables.Basic

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace AbcFoundations.Heights

section General
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]

theorem totalVariation_le_of_forall_le {p q : Measure α} [IsProbabilityMeasure p] [IsProbabilityMeasure q] {ε : ℝ}
    (h : ∀ A, p.real A ≤ q.real A + ε) : tv p q ≤ ε := by
  refine ciSup_le fun A => abs_sub_le_iff.2 ⟨by linarith [h A], ?_⟩
  have hc := h Aᶜ
  rw [probReal_compl_eq_one_sub (MeasurableSet.of_discrete),
    probReal_compl_eq_one_sub (MeasurableSet.of_discrete)] at hc
  linarith

theorem uniformOn_real {A : Set α} (hA : A.Finite) (S : Set α) :
    (uniformOn A).real S = ((A ∩ S).ncard : ℝ) / A.ncard := by
  have hS : (A ∩ S).Finite := hA.inter_of_left S
  rw [measureReal_def, uniformOn, cond_apply MeasurableSet.of_discrete, Measure.count_apply_finite _ hA,
    Measure.count_apply_finite _ hS, Set.ncard_eq_toFinset_card _ hA, Set.ncard_eq_toFinset_card _ hS]
  simp [div_eq_inv_mul]

theorem totalVariation_uniformOn_le {A B : Set α} (hA : A.Finite) (hB : B.Finite) (hA' : A.Nonempty) (hB' : B.Nonempty)
    {d : ℝ} (h₁ : ((A \ B).ncard : ℝ) ≤ d) (h₂ : ((B \ A).ncard : ℝ) ≤ d) :
    tv (uniformOn A) (uniformOn B) ≤ 2 * d / A.ncard := by
  have := isProbabilityMeasure_uniformOn hA hA'
  have := isProbabilityMeasure_uniformOn hB hB'
  have ha : (0 : ℝ) < A.ncard := by exact_mod_cast (Set.ncard_pos hA).2 hA'
  have hb : (0 : ℝ) < B.ncard := by exact_mod_cast (Set.ncard_pos hB).2 hB'
  refine totalVariation_le_of_forall_le fun S => ?_
  rw [uniformOn_real hA, uniformOn_real hB]
  have e₁ : ((A ∩ S).ncard : ℝ) ≤ (B ∩ S).ncard + d := by
    have : (A ∩ S).ncard ≤ (B ∩ S).ncard + (A \ B).ncard :=
      (Set.ncard_le_ncard (by intro x hx; by_cases x ∈ B <;> simp_all)
        ((hB.inter_of_left S).union (hA.sdiff))).trans (Set.ncard_union_le _ _)
    have : ((A ∩ S).ncard : ℝ) ≤ (B ∩ S).ncard + (A \ B).ncard := by exact_mod_cast this
    linarith
  have e₂ : (B.ncard : ℝ) ≤ A.ncard + d := by
    have : B.ncard ≤ A.ncard + (B \ A).ncard :=
      (Set.ncard_le_ncard (by intro x hx; by_cases x ∈ A <;> simp_all)
        (hA.union (hB.sdiff))).trans (Set.ncard_union_le _ _)
    have : (B.ncard : ℝ) ≤ A.ncard + (B \ A).ncard := by exact_mod_cast this
    linarith
  have e₃ : ((B ∩ S).ncard : ℝ) ≤ B.ncard := by exact_mod_cast Set.ncard_le_ncard Set.inter_subset_left hB
  have hd : 0 ≤ d := le_trans (Nat.cast_nonneg _) h₁
  have e₄ : ((B ∩ S).ncard : ℝ) / A.ncard ≤ (B ∩ S).ncard / B.ncard + d / A.ncard := by
    rw [div_add_div _ _ hb.ne' ha.ne', div_le_div_iff₀ ha (mul_pos hb ha)]
    have h0 : (0 : ℝ) ≤ (B ∩ S).ncard := Nat.cast_nonneg _
    have : ((B ∩ S).ncard : ℝ) * B.ncard ≤ (B ∩ S).ncard * A.ncard + B.ncard * d := by nlinarith
    nlinarith
  have e₅ : ((A ∩ S).ncard : ℝ) / A.ncard ≤ ((B ∩ S).ncard + d) / A.ncard := by gcongr
  rw [add_div] at e₅
  have : 2 * d / A.ncard = d / A.ncard + d / A.ncard := by ring
  linarith

theorem uniformOn_map {A : Set α} (hA : A.Finite) {f : α → β} (hf : Function.Injective f) :
    (uniformOn A).map f = uniformOn (f '' A) := by
  ext S hS
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, map_measureReal_apply (Measurable.of_discrete) hS, uniformOn_real hA,
    uniformOn_real (hA.image f), ← Set.image_inter_preimage, Set.ncard_image_of_injective _ hf,
    Set.ncard_image_of_injective _ hf]

theorem uniformOn_real_singleton {A : Set α} (hA : A.Finite) (a : α) [Decidable (a ∈ A)] :
    (uniformOn A).real {a} = if a ∈ A then 1 / (A.ncard : ℝ) else 0 := by
  rw [uniformOn_real hA]
  split_ifs with h
  · simp [Set.inter_eq_self_of_subset_right (Set.singleton_subset_iff.2 h)]
  · simp [Set.inter_singleton_eq_empty.2 h]

theorem uniformOn_prod [Countable α] [Countable β] {A : Set α} {B : Set β} (hA : A.Finite) (hB : B.Finite) :
    (uniformOn A).prod (uniformOn B) = uniformOn (A ×ˢ B) := by
  classical
  refine Measure.ext_of_singleton fun c => ?_
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, uniformOn_real_singleton (hA.prod hB), ← Set.singleton_prod_singleton,
    measureReal_prod_prod, uniformOn_real_singleton hA, uniformOn_real_singleton hB, Set.ncard_prod]
  by_cases h : c.1 ∈ A <;> by_cases h' : c.2 ∈ B <;> simp [h, h', mul_comm]

theorem totalVariation_shear_le [Countable α] [Countable β] (p p' : Measure α) (q : Measure β) [IsProbabilityMeasure p]
    [IsProbabilityMeasure p'] [IsProbabilityMeasure q] (f : β → α → α) (bad : Set β) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ v ∉ bad, tv (p.map (f v)) p' ≤ ε) :
    tv ((p.prod q).map fun c => (f c.2 c.1, c.2)) (p'.prod q) ≤ ε + q.real bad := by
  refine totalVariation_le_of_forall_le fun A => ?_
  have key : ((p.prod q).map fun c => (f c.2 c.1, c.2)) A ≤ (p'.prod q) A + (ENNReal.ofReal ε + q bad) := by
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      Measure.prod_apply_symm MeasurableSet.of_discrete, Measure.prod_apply_symm MeasurableSet.of_discrete]
    have e : ENNReal.ofReal ε + q bad = ∫⁻ v, ENNReal.ofReal ε + bad.indicator 1 v ∂q := by
      rw [lintegral_add_left Measurable.of_discrete, lintegral_indicator_one MeasurableSet.of_discrete]
      simp
    rw [e, ← lintegral_add_left Measurable.of_discrete]
    refine lintegral_mono fun v => ?_
    by_cases hv : v ∈ bad
    · simp only [Set.indicator_of_mem hv, Pi.one_apply]
      exact prob_le_one.trans (le_add_left le_add_self)
    · have h1 := (abs_sub_le_iff.1 ((abs_sub_le_totalVariation (p.map (f v)) p' ((fun x => (x, v)) ⁻¹' A)).trans (h v hv))).1
      rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete, sub_le_iff_le_add'] at h1
      have h2 := ENNReal.ofReal_le_ofReal h1
      rw [ENNReal.ofReal_add measureReal_nonneg hε, ofReal_measureReal, ofReal_measureReal] at h2
      simp only [Set.indicator_of_notMem hv, add_zero]
      exact h2
  have h2 := ENNReal.toReal_mono (by finiteness) key
  rwa [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_ofReal hε] at h2

omit [DiscreteMeasurableSpace α] in
theorem pi_map_comp {σ τ : Type} [Fintype σ] [Fintype τ] (μ : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    (e : τ ↪ σ) : (Measure.pi μ).map (fun x b => x (e b)) = Measure.pi fun b => μ (e b) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).precomp e.injective
  rw [iIndepFun_iff_map_fun_eq_pi_map fun b => (measurable_pi_apply _).aemeasurable] at h
  rw [h]
  congr 1
  funext b
  exact (measurePreserving_eval μ (e b)).map_eq
end General

section Box
noncomputable abbrev resLaw (u : ℤ) : Measure ℤ := uniformOn (Set.Ico (0 : ℤ) u)

theorem resLaw_prob {u : ℤ} (hu : 1 ≤ u) : IsProbabilityMeasure (resLaw u) :=
  isProbabilityMeasure_uniformOn (Set.finite_Ico _ _) ⟨0, le_rfl, hu⟩

private theorem floor_exp_nonneg (z : ℝ) : 0 ≤ ⌊Real.exp z⌋ := Int.floor_nonneg.2 (Real.exp_pos z).le

private theorem exp_le_ncard (z : ℝ) : Real.exp z ≤ (Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).ncard := by
  have h0 := floor_exp_nonneg z
  have h1 := Int.lt_floor_add_one (Real.exp z)
  have h2 : (((Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).ncard : ℤ) : ℝ) = ((2 * ⌊Real.exp z⌋ + 1 : ℤ) : ℝ) := by
    rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc_of_le _ _ (by omega)]
    congr 1
    ring
  have h3 : (0 : ℝ) ≤ ⌊Real.exp z⌋ := by exact_mod_cast h0
  push_cast at h2
  linarith

private theorem ncard_le_of_subset_Ico {S : Set ℤ} {a d : ℤ} (hd : 0 ≤ d) (h : S ⊆ Set.Ico a (a + d)) :
    (S.ncard : ℝ) ≤ d := by
  have h1 := Set.ncard_le_ncard h (Set.finite_Ico _ _)
  have h2 : ((Set.Ico a (a + d)).ncard : ℤ) = d := by
    rw [← Finset.coe_Ico, Set.ncard_coe_finset, Int.card_Ico_of_le _ _ (by omega)]
    ring
  have : (S.ncard : ℤ) ≤ d := by omega
  exact_mod_cast this

private theorem totalVariation_boxLaw_uniformOn_le {z : ℝ} {B : Set ℤ} (hB : B.Finite) (hB' : B.Nonempty) {d : ℝ}
    (h₁ : ((Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋ \ B).ncard : ℝ) ≤ d)
    (h₂ : ((B \ Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).ncard : ℝ) ≤ d) :
    tv (boxLaw z) (uniformOn B) ≤ 2 * d / Real.exp z := by
  have h0 := floor_exp_nonneg z
  have hd : 0 ≤ d := le_trans (Nat.cast_nonneg _) h₁
  refine (totalVariation_uniformOn_le (Set.finite_Icc _ _) hB ⟨0, by simp [h0]⟩ hB' h₁ h₂).trans ?_
  gcongr
  exact exp_le_ncard z

theorem totalVariation_boxLaw_shift_le (z : ℝ) (m : ℤ) : tv ((boxLaw z).map (· + m)) (boxLaw z) ≤ 2 * |(m : ℝ)| / Real.exp z := by
  have h0 := floor_exp_nonneg z
  rw [totalVariation_comm, boxLaw, uniformOn_map (Set.finite_Icc _ _) (add_left_injective m), Set.image_add_const_Icc,
    ← Int.cast_abs]
  refine totalVariation_boxLaw_uniformOn_le (Set.finite_Icc _ _) ⟨m, by simp [h0]⟩ ?_ ?_
  · rcases le_total 0 m with hm | hm
    · refine ncard_le_of_subset_Ico (a := -⌊Real.exp z⌋) (abs_nonneg m) fun x hx => ?_
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, abs_of_nonneg hm] at hx ⊢
      omega
    · refine ncard_le_of_subset_Ico (a := ⌊Real.exp z⌋ + m + 1) (abs_nonneg m) fun x hx => ?_
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, abs_of_nonpos hm] at hx ⊢
      omega
  · rcases le_total 0 m with hm | hm
    · refine ncard_le_of_subset_Ico (a := ⌊Real.exp z⌋ + 1) (abs_nonneg m) fun x hx => ?_
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, abs_of_nonneg hm] at hx ⊢
      omega
    · refine ncard_le_of_subset_Ico (a := -⌊Real.exp z⌋ + m) (abs_nonneg m) fun x hx => ?_
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, abs_of_nonpos hm] at hx ⊢
      omega

noncomputable abbrev divLaw (z : ℝ) (u : ℕ) : Measure (ℤ × ℤ) := (boxLaw (z - Real.log u)).prod (resLaw u)

theorem divLaw_prob (z : ℝ) {u : ℕ} (hu : 1 ≤ u) : IsProbabilityMeasure (divLaw z u) := by
  have := resLaw_prob (u := u) (by exact_mod_cast hu)
  infer_instance

private theorem exists_div_model (z : ℝ) {u : ℕ} (hu : 1 ≤ u) : ∃ ρ : Measure ℤ, IsProbabilityMeasure ρ ∧
    ρ.map (fun x => (x / (u : ℤ), x % (u : ℤ))) = divLaw z u ∧ tv (boxLaw z) ρ ≤ 2 * u / Real.exp z := by
  have h0 := floor_exp_nonneg z
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have hM : ⌊Real.exp (z - Real.log u)⌋ = ⌊Real.exp z⌋ / u := by
    rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hu), Int.floor_div_natCast]
  set M := ⌊Real.exp z⌋ with hMdef
  have hq : 0 ≤ M / u := Int.ediv_nonneg h0 hu'.le
  have hdiv := Int.mul_ediv_add_emod M u
  have hr0 := Int.emod_nonneg M hu'.ne'
  have hr1 := Int.emod_lt_of_pos M hu'
  have hne : (Set.Ico (-(u * (M / u))) (u * (M / u) + u) : Set ℤ).Nonempty :=
    ⟨0, by constructor <;> nlinarith [mul_nonneg hu'.le hq]⟩
  refine ⟨uniformOn (Set.Ico (-(u * (M / u))) (u * (M / u) + u)),
    isProbabilityMeasure_uniformOn (Set.finite_Ico _ _) hne, ?_, ?_⟩
  · have hinj : Function.Injective fun x : ℤ => (x / (u : ℤ), x % (u : ℤ)) := fun x y hxy => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj hxy
      rw [← Int.mul_ediv_add_emod x u, ← Int.mul_ediv_add_emod y u, h1, h2]
    rw [uniformOn_map (Set.finite_Ico _ _) hinj, divLaw, boxLaw, hM,
      uniformOn_prod (Set.finite_Icc _ _) (Set.finite_Ico _ _)]
    congr 1
    ext ⟨a, b⟩
    simp only [Set.mem_image, Set.mem_Ico, Set.mem_prod, Set.mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl, rfl⟩
      refine ⟨⟨?_, ?_⟩, Int.emod_nonneg x hu'.ne', Int.emod_lt_of_pos x hu'⟩
      · rw [Int.le_ediv_iff_mul_le hu']
        linarith
      · rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hu']
        linarith
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      refine ⟨b + u * a, ⟨by nlinarith, by nlinarith⟩, ?_, ?_⟩
      · rw [Int.add_mul_ediv_left _ _ hu'.ne', Int.ediv_eq_zero_of_lt h3 h4, zero_add]
      · rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt h3 h4]
  · rw [← Int.cast_natCast u]
    refine totalVariation_boxLaw_uniformOn_le (Set.finite_Ico _ _) hne ?_ ?_
    · refine ncard_le_of_subset_Ico (a := -M) hu'.le fun x hx => ?_
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, ← hMdef] at hx ⊢
      omega
    · refine ncard_le_of_subset_Ico (a := M + 1) hu'.le fun x hx => ?_
      simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, ← hMdef] at hx ⊢
      omega

theorem totalVariation_boxLaw_divLaw_le (z : ℝ) {u : ℕ} (hu : 1 ≤ u) :
    tv ((boxLaw z).map fun x => (x / (u : ℤ), x % (u : ℤ))) (divLaw z u) ≤ 2 * u / Real.exp z := by
  obtain ⟨ρ, _, h₁, h₂⟩ := exists_div_model z hu
  rw [← h₁]
  exact (totalVariation_map_le _ _ _).trans h₂

theorem totalVariation_divLaw_boxLaw_le (z : ℝ) {u : ℕ} (hu : 1 ≤ u) :
    tv ((divLaw z u).map fun c => (u : ℤ) * c.1 + c.2) (boxLaw z) ≤ 2 * u / Real.exp z := by
  obtain ⟨ρ, _, h₁, h₂⟩ := exists_div_model z hu
  rw [← h₁, Measure.map_map Measurable.of_discrete Measurable.of_discrete, totalVariation_comm]
  have : ((fun c : ℤ × ℤ => (u : ℤ) * c.1 + c.2) ∘ fun x => (x / (u : ℤ), x % (u : ℤ))) = id :=
    funext fun x => Int.mul_ediv_add_emod x u
  rwa [this, Measure.map_id]

theorem totalVariation_boxLaw_ediv_le (z : ℝ) {u : ℕ} (hu : 1 ≤ u) :
    tv ((boxLaw z).map fun x => x / (u : ℤ)) (boxLaw (z - Real.log u)) ≤ 2 * u / Real.exp z := by
  have := resLaw_prob (u := u) (by exact_mod_cast hu)
  have h := (totalVariation_map_le _ _ Prod.fst).trans (totalVariation_boxLaw_divLaw_le z hu)
  rwa [Measure.map_map Measurable.of_discrete Measurable.of_discrete, Measure.map_fst_prod, measure_univ,
    one_smul] at h

theorem totalVariation_boxLaw_emod_le (z : ℝ) {u : ℕ} (hu : 1 ≤ u) :
    tv ((boxLaw z).map fun x => x % (u : ℤ)) (resLaw u) ≤ 2 * u / Real.exp z := by
  have := resLaw_prob (u := u) (by exact_mod_cast hu)
  have h := (totalVariation_map_le _ _ Prod.snd).trans (totalVariation_boxLaw_divLaw_le z hu)
  rwa [Measure.map_map Measurable.of_discrete Measurable.of_discrete, Measure.map_snd_prod, measure_univ,
    one_smul] at h

theorem map_emod_one (p : Measure ℤ) [IsProbabilityMeasure p] : p.map (fun x => x % (1 : ℤ)) = resLaw 1 := by
  have h : Set.Ico (0 : ℤ) 1 = {0} := by ext x; simp only [Set.mem_Ico, Set.mem_singleton_iff]; omega
  simp only [Int.emod_one, Measure.map_const, measure_univ, one_smul, resLaw, h]
  ext S hS
  classical
  rw [uniformOn_singleton, Measure.dirac_apply, Set.indicator_apply]
  rfl

theorem totalVariation_pi_emod_le_sum {σ : Type} [Fintype σ] (z : σ → ℝ) (Q : σ → ℕ) (hQ : ∀ α, 1 ≤ Q α) :
    tv ((Measure.pi fun α => boxLaw (z α)).map fun x α => x α % (Q α : ℤ)) (Measure.pi fun α => resLaw (Q α)) ≤
      ∑ α, tv ((boxLaw (z α)).map fun x => x % (Q α : ℤ)) (resLaw (Q α)) := by
  have := fun α => resLaw_prob (u := Q α) (by exact_mod_cast hQ α)
  rw [Measure.pi_map_pi (f := fun α (x : ℤ) => x % (Q α : ℤ)) fun _ => Measurable.of_discrete.aemeasurable]
  exact totalVariation_pi_le _ _
end Box

end AbcFoundations.Heights
