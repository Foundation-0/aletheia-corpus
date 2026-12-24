/- Reading edition
Bounds total variation distances between uniform measures on finite integer sets,
including shifted intervals and quotient remainder decompositions, showing reduction
modulo u is nearly uniform up to 2u/eᶻ.
-/

module

public import P.Auxiliary.T.TotalVariationAndBoxLawLemmas

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace AuxiliaryTheory.GrowthScaleModels

section ImportedGeneralCase
variable {α β : Type} [MeasurableSpace α] [MeasurableSpace β] [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β]

theorem tvDist_le_of_real_le_add {p q : Measure α} [IsProbabilityMeasure p] [IsProbabilityMeasure q] {ε : ℝ}
    (h : ∀ A, p.real A ≤ q.real A + ε) : totalVariationDistance p q ≤ ε := by
  refine ciSup_le fun A => ?_
  have h2 := h Aᶜ
  rw [probReal_compl_eq_one_sub MeasurableSet.of_discrete,
    probReal_compl_eq_one_sub MeasurableSet.of_discrete] at h2
  exact abs_le.2 ⟨by linarith [h A], by linarith [h A]⟩

theorem uniformOn_real_eq_ncard_div {A : Set α} (hA : A.Finite) (S : Set α) :
    (uniformOn A).real S = ((A ∩ S).ncard : ℝ) / A.ncard := by
  have hS : (A ∩ S).Finite := hA.inter_of_left S
  rw [measureReal_def, uniformOn, cond_apply MeasurableSet.of_discrete, Measure.count_apply_finite _ hA,
    Measure.count_apply_finite _ hS, Set.ncard_eq_toFinset_card _ hA, Set.ncard_eq_toFinset_card _ hS,
    ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, div_eq_inv_mul]

omit [MeasurableSpace α] [DiscreteMeasurableSpace α] in
private theorem ncard_le_add_ncard_diff {X Y : Set α} (hX : X.Finite) (hY : Y.Finite) :
    (X.ncard : ℝ) ≤ Y.ncard + (X \ Y).ncard := by
  have : X.ncard ≤ Y.ncard + (X \ Y).ncard :=
    (Set.ncard_le_ncard (fun x hx => by by_cases x ∈ Y <;> simp_all) (hY.union hX.sdiff)).trans
      (Set.ncard_union_le _ _)
  exact_mod_cast this

theorem tvDist_uniformOn_le_of_diff_le {A B : Set α} (hA : A.Finite) (hB : B.Finite) (hA' : A.Nonempty) (hB' : B.Nonempty)
    {d : ℝ} (h₁ : ((A \ B).ncard : ℝ) ≤ d) (h₂ : ((B \ A).ncard : ℝ) ≤ d) :
    totalVariationDistance (uniformOn A) (uniformOn B) ≤ 2 * d / A.ncard := by
  have := isProbabilityMeasure_uniformOn hA hA'
  have := isProbabilityMeasure_uniformOn hB hB'
  have ha : (0 : ℝ) < A.ncard := by exact_mod_cast (Set.ncard_pos hA).2 hA'
  have hb : (0 : ℝ) < B.ncard := by exact_mod_cast (Set.ncard_pos hB).2 hB'
  have hd : 0 ≤ d := (Nat.cast_nonneg _).trans h₁
  refine tvDist_le_of_real_le_add fun S => ?_
  rw [uniformOn_real_eq_ncard_div hA, uniformOn_real_eq_ncard_div hB]
  have e₁ : ((A ∩ S).ncard : ℝ) ≤ (B ∩ S).ncard + d := by
    have h := ncard_le_add_ncard_diff (hA.inter_of_left S) (hB.inter_of_left S)
    have h' : (((A ∩ S) \ (B ∩ S)).ncard : ℝ) ≤ (A \ B).ncard := by
      exact_mod_cast Set.ncard_le_ncard (fun x (hx : x ∈ (A ∩ S) \ (B ∩ S)) => (⟨hx.1.1, fun hxB => hx.2 ⟨hxB, hx.1.2⟩⟩ : x ∈ A \ B)) hA.sdiff
    linarith
  have e₂ : (B.ncard : ℝ) ≤ A.ncard + d := by linarith [ncard_le_add_ncard_diff (X := B) hB hA]
  have e₃ : ((B ∩ S).ncard : ℝ) ≤ B.ncard := by exact_mod_cast Set.ncard_le_ncard Set.inter_subset_left hB
  have hba : (B.ncard : ℝ) / A.ncard ≤ 1 + d / A.ncard := by
    rw [div_le_iff₀ ha, add_mul, one_mul, div_mul_cancel₀ _ ha.ne']
    linarith
  have hxa : ((B ∩ S).ncard : ℝ) / A.ncard = (B ∩ S).ncard / B.ncard * (B.ncard / A.ncard) := by
    field_simp
  have e₄ : ((B ∩ S).ncard : ℝ) / A.ncard ≤ (B ∩ S).ncard / B.ncard + d / A.ncard := by
    rw [hxa]
    nlinarith [mul_le_mul_of_nonneg_left hba (div_nonneg (Nat.cast_nonneg _) hb.le : (0 : ℝ) ≤ (B ∩ S).ncard / B.ncard),
      mul_le_of_le_one_left (div_nonneg hd ha.le) ((div_le_one hb).2 e₃)]
  have e₅ : ((A ∩ S).ncard : ℝ) / A.ncard ≤ ((B ∩ S).ncard + d) / A.ncard := by gcongr
  linarith [add_div ((B ∩ S).ncard : ℝ) d A.ncard, show 2 * d / A.ncard = d / A.ncard + d / A.ncard by ring]

theorem map_uniformOn_of_injective {A : Set α} (hA : A.Finite) {f : α → β} (hf : Function.Injective f) :
    (uniformOn A).map f = uniformOn (f '' A) := by
  ext S hS
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  change ((uniformOn A).map f).real S = (uniformOn (f '' A)).real S
  rw [map_measureReal_apply Measurable.of_discrete hS, uniformOn_real_eq_ncard_div hA, uniformOn_real_eq_ncard_div (hA.image f),
    Set.ncard_image_of_injective A hf, ← Set.image_inter_preimage, Set.ncard_image_of_injective _ hf]

theorem uniformOn_real_singleton {A : Set α} (hA : A.Finite) (a : α) [Decidable (a ∈ A)] :
    (uniformOn A).real {a} = if a ∈ A then 1 / (A.ncard : ℝ) else 0 := by
  rw [uniformOn_real_eq_ncard_div hA]
  by_cases h : a ∈ A
  · simp only [h, ↓reduceIte, Set.inter_eq_right.2 (Set.singleton_subset_iff.2 h), Set.ncard_singleton, Nat.cast_one]
  · simp only [h, ↓reduceIte, Set.inter_singleton_eq_empty.2 h, Set.ncard_empty, Nat.cast_zero, zero_div]

theorem uniformOn_prod_uniformOn [Countable α] [Countable β] {A : Set α} {B : Set β} (hA : A.Finite) (hB : B.Finite) :
    (uniformOn A).prod (uniformOn B) = uniformOn (A ×ˢ B) := by
  classical
  refine Measure.ext_of_singleton fun ⟨x, y⟩ => ?_
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 ?_
  change ((uniformOn A).prod (uniformOn B)).real {(x, y)} = (uniformOn (A ×ˢ B)).real {(x, y)}
  rw [uniformOn_real_singleton (hA.prod hB), Set.ncard_prod, ← Set.singleton_prod_singleton,
    measureReal_prod_prod, uniformOn_real_singleton hA, uniformOn_real_singleton hB]
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx, hy, mul_comm]

theorem tvDist_skew_prod_le [Countable α] [Countable β] (p p' : Measure α) (q : Measure β) [IsProbabilityMeasure p]
    [IsProbabilityMeasure p'] [IsProbabilityMeasure q] (f : β → α → α) (badLocus : Set β) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ v ∉ badLocus, totalVariationDistance (p.map (f v)) p' ≤ ε) :
    totalVariationDistance ((p.prod q).map fun c => (f c.2 c.1, c.2)) (p'.prod q) ≤ ε + q.real badLocus := by
  refine tvDist_le_of_real_le_add fun A => ?_
  have sec : ∀ v, p ((fun x => (x, v)) ⁻¹' ((fun c : α × β => (f c.2 c.1, c.2)) ⁻¹' A)) ≤
      p' ((fun x => (x, v)) ⁻¹' A) + (ENNReal.ofReal ε + badLocus.indicator 1 v) := fun v => by
    by_cases hWitness : v ∈ badLocus
    · rw [Set.indicator_of_mem hWitness, Pi.one_apply]
      exact prob_le_one.trans (le_add_left le_add_self)
    · rw [Set.indicator_of_notMem hWitness, add_zero]
      have h1 := (abs_le.1 ((abs_sub_le_total_variation (p.map (f v)) p' ((fun x => (x, v)) ⁻¹' A)).trans (h v hWitness))).2
      rw [map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete] at h1
      calc p ((fun x => (x, v)) ⁻¹' ((fun c : α × β => (f c.2 c.1, c.2)) ⁻¹' A))
          = ENNReal.ofReal (p.real (f v ⁻¹' ((fun x => (x, v)) ⁻¹' A))) := by
            rw [ofReal_measureReal]; rfl
        _ ≤ ENNReal.ofReal (p'.real ((fun x => (x, v)) ⁻¹' A) + ε) := ENNReal.ofReal_le_ofReal (by linarith)
        _ = p' ((fun x => (x, v)) ⁻¹' A) + ENNReal.ofReal ε := by
            rw [ENNReal.ofReal_add measureReal_nonneg hε, ofReal_measureReal]
  have key : ((p.prod q).map fun c => (f c.2 c.1, c.2)) A ≤ (p'.prod q) A + (ENNReal.ofReal ε + q badLocus) := by
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,
      Measure.prod_apply_symm MeasurableSet.of_discrete, Measure.prod_apply_symm MeasurableSet.of_discrete]
    refine (lintegral_mono sec).trans_eq ?_
    rw [lintegral_add_left Measurable.of_discrete, lintegral_add_left measurable_const,
      lintegral_indicator_one MeasurableSet.of_discrete, lintegral_const, measure_univ, mul_one]
  rw [← ENNReal.ofReal_le_ofReal_iff (add_nonneg measureReal_nonneg (add_nonneg hε measureReal_nonneg)),
    ENNReal.ofReal_add measureReal_nonneg (add_nonneg hε measureReal_nonneg),
    ENNReal.ofReal_add hε measureReal_nonneg, ofReal_measureReal, ofReal_measureReal, ofReal_measureReal]
  exact key

omit [DiscreteMeasurableSpace α] in
theorem map_pi_comp_embedding {σ τ : Type} [Fintype σ] [Fintype τ] (μ : σ → Measure α) [∀ a, IsProbabilityMeasure (μ a)]
    (e : τ ↪ σ) : (Measure.pi μ).map (fun x b => x (e b)) = Measure.pi fun b => μ (e b) := by
  have hind : iIndepFun (fun b (x : σ → α) => x (e b)) (Measure.pi μ) :=
    (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).precomp e.injective
  rw [(iIndepFun_iff_map_fun_eq_pi_map fun b => (measurable_pi_apply (e b)).aemeasurable).1 hind]
  exact congrArg Measure.pi (funext fun b => (measurePreserving_eval μ (e b)).map_eq)
end ImportedGeneralCase

section Box
noncomputable abbrev uniformMod (u : ℤ) : Measure ℤ := uniformOn (Set.Ico (0 : ℤ) u)

theorem isProbabilityMeasure_uniformMod {u : ℤ} (hu : 1 ≤ u) : IsProbabilityMeasure (uniformMod u) :=
  isProbabilityMeasure_uniformOn (Set.finite_Ico 0 u) (Set.nonempty_Ico.2 (by omega))

private theorem floor_exp_nonneg (z : ℝ) : 0 ≤ ⌊Real.exp z⌋ := Int.floor_nonneg.2 (Real.exp_pos z).le

private theorem exp_le_box_ncard (z : ℝ) : Real.exp z ≤ (Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).ncard := by
  have h0 := floor_exp_nonneg z
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]
  have h1 : (((⌊Real.exp z⌋ + 1 - -⌊Real.exp z⌋).toNat : ℕ) : ℝ) = 2 * (⌊Real.exp z⌋ : ℝ) + 1 := by
    have : (((⌊Real.exp z⌋ + 1 - -⌊Real.exp z⌋).toNat : ℕ) : ℤ) = 2 * ⌊Real.exp z⌋ + 1 := by omega
    exact_mod_cast this
  rw [h1]
  linarith [Int.lt_floor_add_one (Real.exp z), (by exact_mod_cast h0 : (0 : ℝ) ≤ ⌊Real.exp z⌋)]

private theorem ncard_le_of_subset_Ico2 {S : Set ℤ} {a d : ℤ} (hd : 0 ≤ d) (h : S ⊆ Set.Ico a (a + d)) :
    (S.ncard : ℝ) ≤ d := by
  have h1 := Set.ncard_le_ncard h (Set.finite_Ico _ _)
  rw [← Finset.coe_Ico, Set.ncard_coe_finset, Int.card_Ico] at h1
  have : ((S.ncard : ℕ) : ℤ) ≤ d := by omega
  exact_mod_cast this

private theorem ncard_Icc_diff_shift_le_abs (a b m : ℤ) :
    ((Set.Icc a b \ Set.Icc (a + m) (b + m)).ncard : ℝ) ≤ |(m : ℝ)| := by
  rw [← Int.cast_abs]
  rcases le_total 0 m with hm | hm
  · refine ncard_le_of_subset_Ico2 (a := a) (abs_nonneg m) fun x hx => ?_
    simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, abs_of_nonneg hm] at hx ⊢
    omega
  · refine ncard_le_of_subset_Ico2 (a := b + m + 1) (abs_nonneg m) fun x hx => ?_
    simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, abs_of_nonpos hm] at hx ⊢
    omega

private theorem tvDist_box_uniformOn_le {z : ℝ} {B : Set ℤ} (hB : B.Finite) (hB' : B.Nonempty) {d : ℝ}
    (h₁ : ((Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋ \ B).ncard : ℝ) ≤ d)
    (h₂ : ((B \ Set.Icc (-⌊Real.exp z⌋) ⌊Real.exp z⌋).ncard : ℝ) ≤ d) :
    totalVariationDistance (uniformExpIntervalMeasure z) (uniformOn B) ≤ 2 * d / Real.exp z := by
  have hd : 0 ≤ d := (Nat.cast_nonneg _).trans h₁
  refine (tvDist_uniformOn_le_of_diff_le (Set.finite_Icc _ _) hB ⟨0, by simp [floor_exp_nonneg z]⟩ hB' h₁ h₂).trans ?_
  exact div_le_div_of_nonneg_left (by linarith) (Real.exp_pos z) (exp_le_box_ncard z)

theorem tvDist_box_translate_le (z : ℝ) (m : ℤ) : totalVariationDistance ((uniformExpIntervalMeasure z).map (· + m)) (uniformExpIntervalMeasure z) ≤ 2 * |(m : ℝ)| / Real.exp z := by
  have h0 := floor_exp_nonneg z
  have h₂ := ncard_Icc_diff_shift_le_abs (-⌊Real.exp z⌋ + m) (⌊Real.exp z⌋ + m) (-m)
  simp only [add_neg_cancel_right, Int.cast_neg, abs_neg] at h₂
  rw [total_variation_symm, uniformExpIntervalMeasure, map_uniformOn_of_injective (Set.finite_Icc _ _) (add_left_injective m), Set.image_add_const_Icc]
  exact tvDist_box_uniformOn_le (Set.finite_Icc _ _) ⟨m, by simp only [Set.mem_Icc]; omega⟩ (ncard_Icc_diff_shift_le_abs _ _ m) h₂

noncomputable abbrev quotRemModel (z : ℝ) (u : ℕ) : Measure (ℤ × ℤ) := (uniformExpIntervalMeasure (z - Real.log u)).prod (uniformMod u)

theorem isProbabilityMeasure_quotRemModel (z : ℝ) {u : ℕ} (hu : 1 ≤ u) : IsProbabilityMeasure (quotRemModel z u) :=
  haveI := isProbabilityMeasure_uniformMod (u := u) (by exact_mod_cast hu); inferInstance

private theorem exists_divMod_exact_approx (z : ℝ) {u : ℕ} (hu : 1 ≤ u) : ∃ ρ : Measure ℤ, IsProbabilityMeasure ρ ∧
    ρ.map (fun x => (x / (u : ℤ), x % (u : ℤ))) = quotRemModel z u ∧ totalVariationDistance (uniformExpIntervalMeasure z) ρ ≤ 2 * u / Real.exp z := by
  have h0 := floor_exp_nonneg z
  have hu' : (0 : ℤ) < u := by exact_mod_cast hu
  have hFloorExpSubLog : ⌊Real.exp (z - Real.log u)⌋ = ⌊Real.exp z⌋ / u := by
    rw [Real.exp_sub, Real.exp_log (by exact_mod_cast hu), Int.floor_div_natCast]
  set M := ⌊Real.exp z⌋ with hM
  set q := M / (u : ℤ) with hq
  have hq' : 0 ≤ q := Int.ediv_nonneg h0 hu'.le
  have hMq : (u : ℤ) * q + M % u = M := Int.mul_ediv_add_emod M u
  have hr := Int.emod_nonneg M hu'.ne'
  have hr' := Int.emod_lt_of_pos M hu'
  set T : Set ℤ := Set.Ico (-(u * q)) (u * q + u) with hT
  have hT' : T.Nonempty := ⟨0, by simp only [hT, Set.mem_Ico]; constructor <;> nlinarith [mul_nonneg hu'.le hq']⟩
  have hinj : Function.Injective fun x : ℤ => (x / (u : ℤ), x % (u : ℤ)) := by
    intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    rw [← Int.mul_ediv_add_emod x u, ← Int.mul_ediv_add_emod y u, hxy.1, hxy.2]
  have himage : (fun x : ℤ => (x / (u : ℤ), x % (u : ℤ))) '' T = Set.Icc (-q) q ×ˢ Set.Ico 0 (u : ℤ) := by
    ext ⟨a, b⟩
    simp only [hT, Set.mem_image, Set.mem_Ico, Set.mem_prod, Set.mem_Icc, Prod.mk.injEq]
    constructor
    · rintro ⟨x, ⟨hx1, hx2⟩, rfl, rfl⟩
      refine ⟨⟨(Int.le_ediv_iff_mul_le hu').2 (by linarith), ?_⟩, Int.emod_nonneg x hu'.ne', Int.emod_lt_of_pos x hu'⟩
      exact Int.lt_add_one_iff.1 ((Int.ediv_lt_iff_lt_mul hu').2 (by linarith))
    · rintro ⟨⟨haLower, haUpper⟩, hb1, hb2⟩
      refine ⟨b + u * a, ⟨by nlinarith, by nlinarith⟩, ?_, ?_⟩
      · rw [Int.add_mul_ediv_left _ _ hu'.ne', Int.ediv_eq_zero_of_lt hb1 hb2, zero_add]
      · rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt hb1 hb2]
  refine ⟨uniformOn T, isProbabilityMeasure_uniformOn (Set.finite_Ico _ _) hT', ?_, ?_⟩
  · rw [map_uniformOn_of_injective (Set.finite_Ico _ _) hinj, himage, quotRemModel, uniformExpIntervalMeasure, hFloorExpSubLog,
      uniformOn_prod_uniformOn (Set.finite_Icc _ _) (Set.finite_Ico _ _)]
  · rw [← Int.cast_natCast u]
    refine tvDist_box_uniformOn_le (Set.finite_Ico _ _) hT' (ncard_le_of_subset_Ico2 (a := -M) hu'.le fun x hx => ?_)
      (ncard_le_of_subset_Ico2 (a := M + 1) hu'.le fun x hx => ?_)
    · simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, ← hM] at hx ⊢
      omega
    · simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_Ico, ← hM] at hx ⊢
      omega

theorem tvDist_box_divMod_le (z : ℝ) {u : ℕ} (hu : 1 ≤ u) :
    totalVariationDistance ((uniformExpIntervalMeasure z).map fun x => (x / (u : ℤ), x % (u : ℤ))) (quotRemModel z u) ≤ 2 * u / Real.exp z := by
  obtain ⟨ρ, _, hρ, hd⟩ := exists_divMod_exact_approx z hu
  rw [← hρ]
  exact (total_variation_map_le _ _ _).trans hd

theorem tvDist_quotRemModel_reconstruct_le (z : ℝ) {u : ℕ} (hu : 1 ≤ u) :
    totalVariationDistance ((quotRemModel z u).map fun c => (u : ℤ) * c.1 + c.2) (uniformExpIntervalMeasure z) ≤ 2 * u / Real.exp z := by
  obtain ⟨ρ, _, hρ, hd⟩ := exists_divMod_exact_approx z hu
  have hDivModCompId : ((fun c : ℤ × ℤ => (u : ℤ) * c.1 + c.2) ∘ fun x => (x / (u : ℤ), x % (u : ℤ))) = id :=
    funext fun x => Int.mul_ediv_add_emod x u
  rw [← hρ, Measure.map_map Measurable.of_discrete Measurable.of_discrete, hDivModCompId, Measure.map_id, total_variation_symm]
  exact hd

theorem tvDist_box_div_le (z : ℝ) {u : ℕ} (hu : 1 ≤ u) :
    totalVariationDistance ((uniformExpIntervalMeasure z).map fun x => x / (u : ℤ)) (uniformExpIntervalMeasure (z - Real.log u)) ≤ 2 * u / Real.exp z := by
  have := isProbabilityMeasure_uniformMod (u := u) (by exact_mod_cast hu)
  calc totalVariationDistance ((uniformExpIntervalMeasure z).map fun x => x / (u : ℤ)) (uniformExpIntervalMeasure (z - Real.log u))
      = totalVariationDistance (((uniformExpIntervalMeasure z).map fun x => (x / (u : ℤ), x % (u : ℤ))).map Prod.fst) ((quotRemModel z u).map Prod.fst) := by
        rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete, quotRemModel, Measure.map_fst_prod,
          measure_univ, one_smul]
        rfl
    _ ≤ _ := (total_variation_map_le _ _ _).trans (tvDist_box_divMod_le z hu)

theorem tvDist_box_mod_le (z : ℝ) {u : ℕ} (hu : 1 ≤ u) :
    totalVariationDistance ((uniformExpIntervalMeasure z).map fun x => x % (u : ℤ)) (uniformMod u) ≤ 2 * u / Real.exp z := by
  have := isProbabilityMeasure_uniformMod (u := u) (by exact_mod_cast hu)
  calc totalVariationDistance ((uniformExpIntervalMeasure z).map fun x => x % (u : ℤ)) (uniformMod u)
      = totalVariationDistance (((uniformExpIntervalMeasure z).map fun x => (x / (u : ℤ), x % (u : ℤ))).map Prod.snd) ((quotRemModel z u).map Prod.snd) := by
        rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete, quotRemModel, Measure.map_snd_prod,
          measure_univ, one_smul]
        rfl
    _ ≤ _ := (total_variation_map_le _ _ _).trans (tvDist_box_divMod_le z hu)

theorem map_mod_one_eq_uniformMod_one (p : Measure ℤ) [IsProbabilityMeasure p] : p.map (fun x => x % (1 : ℤ)) = uniformMod 1 := by
  have h1 : Set.Ico (0 : ℤ) 1 = {0} := by ext x; simp only [Set.mem_Ico, Set.mem_singleton_iff]; omega
  simp only [Int.emod_one, Measure.map_const, measure_univ, one_smul, uniformMod, h1]
  ext S hS
  classical
  rw [uniformOn_singleton]
  by_cases h : (0 : ℤ) ∈ S <;> simp [h, Measure.dirac_apply' _ hS]

theorem tvDist_pi_box_mod_le_sum {σ : Type} [Fintype σ] (z : σ → ℝ) (Q : σ → ℕ) (hQ : ∀ α, 1 ≤ Q α) :
    totalVariationDistance ((Measure.pi fun α => uniformExpIntervalMeasure (z α)).map fun x α => x α % (Q α : ℤ)) (Measure.pi fun α => uniformMod (Q α)) ≤
      ∑ α, totalVariationDistance ((uniformExpIntervalMeasure (z α)).map fun x => x % (Q α : ℤ)) (uniformMod (Q α)) := by
  have := fun α => isProbabilityMeasure_uniformMod (u := Q α) (by exact_mod_cast hQ α)
  rw [Measure.pi_map_pi (f := fun α (x : ℤ) => x % (Q α : ℤ)) fun _ => Measurable.of_discrete.aemeasurable]
  exact total_variation_pi_le_sum _ _
end Box

end AuxiliaryTheory.GrowthScaleModels
