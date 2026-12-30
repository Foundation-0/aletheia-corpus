module

public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationJointLaw

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations
namespace Fil
variable {L : Type*} [RkLat L]

theorem val_mono {a b : L} (h : a ≤ b) : val a ≤ val b := ValLat.strict.monotone h
theorem val_nonneg (a : L) : 0 ≤ val a := RkLat.val_bot (L := L) ▸ val_mono bot_le
theorem val_le_mass (a : L) : val a ≤ mass L := val_mono le_top

instance (x y : Fil L) : IsFiniteMeasure (law2 x y) := (exists_law x y).choose_spec.1
instance (x : Fil L) : IsFiniteMeasure x.law := by unfold law; infer_instance
theorem jointLaw_Ici_prod_Ici (x y : Fil L) (a b : ℝ) : (law2 x y).real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b) :=
  (exists_law x y).choose_spec.2 a b

theorem tendsto_val_step (y : Fil L) : Tendsto (fun n : ℕ => val (y.step (-n))) atTop (𝓝 (mass L)) := by
  have mono : Monotone fun n : ℕ => y.step (-n) := fun m n h => y.anti (neg_le_neg (Nat.cast_le.2 h))
  obtain ⟨b, hb, lim⟩ := ValLat.up _ mono ⟨mass L, by rintro _ ⟨n, rfl⟩; exact val_le_mass _⟩
  have top : b = ⊤ := by
    refine top_le_iff.1 (y.top ▸ iSup_le fun a => ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    exact (y.anti (by linarith)).trans (hb n)
  rwa [top] at lim

theorem tendsto_val_inf_step (S : L) (y : Fil L) :
    Tendsto (fun n : ℕ => val (S ⊓ y.step (-n))) atTop (𝓝 (val S)) := by
  have low : Tendsto (fun n : ℕ => val S + val (y.step (-n)) - mass L) atTop (𝓝 (val S)) := by
    simpa using ((tendsto_val_step y).const_add (val S)).sub_const (mass L)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun n => ?_) fun n => val_mono inf_le_left
  have := ValLat.modular S (y.step (-n))
  have := val_le_mass (S ⊔ y.step (-n))
  dsimp only
  linarith

theorem measure_ext_quadrant {μ ν : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = ν.real (Ici a ×ˢ Ici b)) : μ = ν := by
  have gen : MeasurableSpace.generateFrom (range (Ici : ℝ → Set ℝ)) = Real.measurableSpace :=
    ((borel_eq_generateFrom_Ici ℝ).symm.trans BorelSpace.measurable_eq.symm)
  have cover : ⋃ n : ℕ, Ici (-n : ℝ) = univ := eq_univ_of_forall fun a => by
    obtain ⟨n, hn⟩ := exists_nat_ge (-a)
    exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩
  have span : IsCountablySpanning (range (Ici : ℝ → Set ℝ)) := ⟨fun n => Ici (-n), fun n => ⟨_, rfl⟩, cover⟩
  refine Measure.ext_of_generateFrom_of_iUnion (image2 (· ×ˢ ·) (range Ici) (range Ici))
    (fun n => Ici (-n : ℝ) ×ˢ Ici (-n : ℝ)) (generateFrom_eq_prod gen gen span span).symm
    (isPiSystem_Ici.prod isPiSystem_Ici) ?_ (fun n => mem_image2_of_mem ⟨_, rfl⟩ ⟨_, rfl⟩)
    (fun n => measure_ne_top _ _) ?_
  · refine eq_univ_of_forall fun p => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (max (-p.1) (-p.2))
    refine mem_iUnion.2 ⟨n, ?_, ?_⟩ <;> simp only [mem_Ici] <;>
      linarith [le_max_left (-p.1) (-p.2), le_max_right (-p.1) (-p.2)]
  · rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact (measureReal_eq_measureReal_iff).1 (h a b)

theorem jointLaw_unique (x y : Fil L) {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (h : ∀ a b, μ.real (Ici a ×ˢ Ici b) = val (x.step a ⊓ y.step b)) : law2 x y = μ :=
  measure_ext_quadrant fun a b => by rw [jointLaw_Ici_prod_Ici, h]

theorem jointLaw_swap (x y : Fil L) : law2 y x = (law2 x y).map Prod.swap :=
  jointLaw_unique _ _ fun a b => by
    rw [map_measureReal_apply measurable_swap (measurableSet_Ici.prod measurableSet_Ici), preimage_swap_prod,
      jointLaw_Ici_prod_Ici, inf_comm]

private theorem tendsto_real_iUnion {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {s : ℕ → Set α} (hs : Monotone s) : Tendsto (fun n => μ.real (s n)) atTop (𝓝 (μ.real (⋃ n, s n))) :=
  (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hs)

private theorem iUnion_Ici_neg : ⋃ n : ℕ, Ici (-n : ℝ) = univ := eq_univ_of_forall fun a => by
  obtain ⟨n, hn⟩ := exists_nat_ge (-a)
  exact mem_iUnion.2 ⟨n, by simp only [mem_Ici]; linarith⟩

private theorem mono_Ici_neg : Monotone fun n : ℕ => Ici (-n : ℝ) :=
  fun _ _ h => Ici_subset_Ici.2 (neg_le_neg (Nat.cast_le.2 h))

theorem jointLaw_Ici_prod_univ (x y : Fil L) (a : ℝ) : (law2 x y).real (Ici a ×ˢ univ) = val (x.step a) := by
  have lim := tendsto_real_iUnion (law2 x y) (s := fun n : ℕ => Ici a ×ˢ Ici (-n : ℝ))
    fun _ _ h => prod_mono le_rfl (mono_Ici_neg h)
  rw [← prod_iUnion, iUnion_Ici_neg] at lim
  simp only [jointLaw_Ici_prod_Ici] at lim
  exact tendsto_nhds_unique lim (tendsto_val_inf_step _ y)

theorem jointLaw_univ_prod_Ici (x y : Fil L) (b : ℝ) : (law2 x y).real (univ ×ˢ Ici b) = val (y.step b) := by
  rw [jointLaw_swap y x, map_measureReal_apply measurable_swap (MeasurableSet.univ.prod measurableSet_Ici),
    preimage_swap_prod, jointLaw_Ici_prod_univ]

private theorem map_fst_Ici (x y : Fil L) (a : ℝ) : ((law2 x y).map Prod.fst).real (Ici a) = val (x.step a) := by
  rw [map_measureReal_apply measurable_fst measurableSet_Ici, ← prod_univ, jointLaw_Ici_prod_univ]

theorem law_Ici (x : Fil L) (a : ℝ) : x.law.real (Ici a) = val (x.step a) := map_fst_Ici x x a

theorem law_univ (x : Fil L) : x.law.real univ = mass L := by
  have lim := tendsto_real_iUnion x.law mono_Ici_neg
  rw [iUnion_Ici_neg] at lim
  simp only [law_Ici] at lim
  exact tendsto_nhds_unique lim (tendsto_val_step x)

theorem law_unique (x : Fil L) {μ : Measure ℝ} [IsFiniteMeasure μ] (h : ∀ a, μ.real (Ici a) = val (x.step a)) :
    x.law = μ :=
  Measure.ext_of_Ici _ _ fun a => (measureReal_eq_measureReal_iff).1 (by rw [law_Ici, h])

theorem map_fst_jointLaw (x y : Fil L) : (law2 x y).map Prod.fst = x.law := (law_unique x (map_fst_Ici x y)).symm

theorem map_snd_jointLaw (x y : Fil L) : (law2 x y).map Prod.snd = y.law := by
  rw [jointLaw_swap y x, Measure.map_map measurable_snd measurable_swap]
  exact map_fst_jointLaw y x

theorem jointLaw_univ (x y : Fil L) : (law2 x y).real univ = mass L := by
  rw [← law_univ x, ← map_fst_jointLaw x y, map_measureReal_apply measurable_fst MeasurableSet.univ, preimage_univ]

theorem law_Iio (x : Fil L) (a : ℝ) : x.law.real (Iio a) = mass L - val (x.step a) := by
  rw [← compl_Ici, measureReal_compl measurableSet_Ici, law_univ, law_Ici]

private theorem tail_lt_top {μ : Measure ℝ} [IsFiniteMeasure μ] {s : ℝ → Set ℝ} {g : ℝ → ℝ}
    (hg : IntegrableOn g (Ioi 0)) (h : ∀ t > 0, g t = t * μ.real (s t)) :
    ∫⁻ t in Ioi 0, μ (s t) * ENNReal.ofReal (t ^ ((2 : ℝ) - 1)) < ∞ := by
  refine lt_of_eq_of_lt ?_ hg.lintegral_lt_top
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [h t ht, ENNReal.ofReal_mul (le_of_lt ht), ofReal_measureReal, mul_comm]
  norm_num

private theorem memLp_of_lintegral {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Measurable f)
    (h : ∫⁻ a, ENNReal.ofReal (f a ^ (2 : ℝ)) ∂μ < ∞) : MemLp f 2 μ := by
  rw [memLp_two_iff_integrable_sq hf.aestronglyMeasurable]
  refine ⟨(hf.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun a => sq_nonneg _)]
  simpa using h

theorem memLp_law (x : Fil L) : MemLp (fun a : ℝ => a) 2 x.law := by
  have m₁ : Measurable fun a : ℝ => max a 0 := by fun_prop
  have m₂ : Measurable fun a : ℝ => max (-a) 0 := by fun_prop
  have pos : MemLp (fun a : ℝ => max a 0) 2 x.law := by
    refine memLp_of_lintegral m₁ ?_
    rw [lintegral_rpow_eq_lintegral_meas_le_mul _ (f := fun a => max a 0) (ae_of_all _ fun a => le_max_right a 0)
      m₁.aemeasurable two_pos]
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tail_lt_top x.sqPos fun t ht => ?_)
    rw [← law_Ici]
    congr 2
    ext a
    simp [ht.not_ge]
  have neg : MemLp (fun a : ℝ => max (-a) 0) 2 x.law := by
    refine memLp_of_lintegral m₂ ?_
    rw [lintegral_rpow_eq_lintegral_meas_lt_mul _ (f := fun a => max (-a) 0)
      (ae_of_all _ fun a => le_max_right (-a) 0) m₂.aemeasurable two_pos]
    have int : IntegrableOn (fun t => -t * (mass L - val (x.step (-t)))) (Ioi 0) := by
      have h := x.sqNeg
      rw [← neg_zero] at h
      exact h.comp_neg_Ioi
    refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (tail_lt_top int.neg fun t ht => ?_)
    rw [Pi.neg_apply, ← law_Iio, neg_mul, neg_neg]
    congr 2
    ext a
    simp [ht.le.not_gt, lt_neg]
  convert pos.sub neg using 1
  ext a
  simp only [Pi.sub_apply]
  rcases le_total a 0 with h | h <;> simp [h]

theorem memLp_fst (x y : Fil L) : MemLp (fun p : ℝ × ℝ => p.1) 2 (law2 x y) := by
  have := memLp_law x
  rw [← map_fst_jointLaw x y] at this
  exact this.comp_of_map measurable_fst.aemeasurable

theorem memLp_snd (x y : Fil L) : MemLp (fun p : ℝ × ℝ => p.2) 2 (law2 x y) := by
  have := memLp_law y
  rw [← map_snd_jointLaw x y] at this
  exact this.comp_of_map measurable_snd.aemeasurable

end Fil

end AbcFoundations
