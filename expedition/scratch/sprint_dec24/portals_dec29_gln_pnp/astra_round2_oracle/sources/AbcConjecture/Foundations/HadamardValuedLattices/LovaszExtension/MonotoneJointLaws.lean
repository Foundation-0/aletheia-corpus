module

public import AbcConjecture.Foundations.HadamardValuedLattices.LovaszExtension.TwoChainLaw

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.Fil.LovaszExtension
variable {L : Type*} [RkLat L]

theorem real_biUnion_eq_val {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ] (z : Fil L) (w : L)
    {s : ℝ → Set Ω} (hs : Antitone s) (h : ∀ a, μ.real (s a) = val (w ⊓ z.step a)) {U : Set ℝ}
    (hU : U.OrdConnected) : μ.real (⋃ a ∈ U, s a) = val (w ⊓ ⨆ a ∈ U, z.step a) := by
  rcases U.eq_empty_or_nonempty with rfl | ne
  · simp [RkLat.val_bot]
  have : Nonempty U := ne.to_subtype
  have anti : Antitone fun a : U => z.step a := fun a b l => z.anti l
  rw [biUnion_eq_iUnion, iSup_subtype', RkLat.inf_iSup_of_directed anti.directed_le]
  exact real_iUnion_eq_val (ι := Uᵒᵈ) (fun a b l => hs l) (fun a b l => inf_le_inf_left w (anti l)) fun a => h _

theorem biUnion_Ici {U : Set ℝ} (hU : IsUpperSet U) : ⋃ a ∈ U, Ici a = U :=
  Subset.antisymm (iUnion₂_subset fun _ ha => hU.Ici_subset ha) fun _ ha => mem_biUnion ha self_mem_Ici

theorem jointLaw_prod_upperSet (x y : Fil L) {U V : Set ℝ} (hU : IsUpperSet U) (hV : IsUpperSet V) :
    (law2 x y).real (U ×ˢ V) = val ((⨆ a ∈ U, x.step a) ⊓ ⨆ b ∈ V, y.step b) := by
  have first : ∀ b, (law2 x y).real (U ×ˢ Ici b) = val ((⨆ a ∈ U, x.step a) ⊓ y.step b) := fun b => by
    rw [inf_comm, ← real_biUnion_eq_val (μ := law2 x y) x (y.step b) (s := fun a => Ici a ×ˢ Ici b)
      (fun _ _ l => prod_mono (Ici_subset_Ici.2 l) le_rfl) (fun a => by rw [jointLaw_Ici_prod_Ici, inf_comm]) hU.ordConnected,
      ← iUnion₂_prod_const, biUnion_Ici hU]
  rw [← real_biUnion_eq_val y _ (fun _ _ l => prod_mono le_rfl (Ici_subset_Ici.2 l)) first hV.ordConnected,
    ← prod_iUnion₂, biUnion_Ici hV]

theorem jointLaw_comp (φ ψ : ℝ → ℝ) (hφ : Lev φ) (hψ : Lev ψ) (x y : Fil L) :
    law2 (comp φ hφ x) (comp ψ hψ y) = (law2 x y).map fun p => (φ p.1, ψ p.2) :=
  jointLaw_unique _ _ fun a b => by
    have meas : Measurable fun p : ℝ × ℝ => (φ p.1, ψ p.2) :=
      (hφ.mono.measurable.comp measurable_fst).prodMk (hψ.mono.measurable.comp measurable_snd)
    rw [map_measureReal_apply meas (measurableSet_Ici.prod measurableSet_Ici), comp_step, comp_step,
      ← jointLaw_prod_upperSet x y (fun _ _ l h => h.trans (hφ.mono l)) fun _ _ l h => h.trans (hψ.mono l)]
    rfl

theorem jointLaw_self (x : Fil L) : law2 x x = x.law.map fun a => (a, a) :=
  jointLaw_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), ← x.anti.map_sup, ← law_Ici,
      ← Ici_inter_Ici]
    rfl

theorem iSup_step_Ici (x : Fil L) (a : ℝ) : ⨆ b ∈ Ici a, x.step b = x.step a :=
  le_antisymm (iSup₂_le fun _ h => x.anti h) (le_iSup₂_of_le a self_mem_Ici le_rfl)

theorem lev_mul (t : ℝ≥0) : Lev fun a => (t : ℝ) * a where
  mono _ _ h := mul_le_mul_of_nonneg_left h t.coe_nonneg
  growth := ⟨t, fun a => by
    rw [abs_mul, abs_of_nonneg t.coe_nonneg]
    exact mul_le_mul_of_nonneg_left (by linarith) t.coe_nonneg⟩

theorem scale_eq_comp (t : ℝ≥0) (x : Fil L) : scale t x = comp _ (lev_mul t) x := by
  ext a
  rw [comp_step]
  rcases eq_or_ne t 0 with rfl | ht
  · rw [scale_step, ite_eq_left rfl, const_step]
    split_ifs with h <;> simp [h, x.top]
  · have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [scale_step_of_ne ht, ← iSup_step_Ici]
    simp only [mem_Ici, div_le_iff₀' pos, mem_ofPred_eq]

theorem jointLaw_scale (s t : ℝ≥0) (x y : Fil L) :
    law2 (scale s x) (scale t y) = (law2 x y).map fun p => ((s : ℝ) * p.1, (t : ℝ) * p.2) := by
  rw [scale_eq_comp, scale_eq_comp, jointLaw_comp]

theorem lev_id : Lev id := ⟨monotone_id, 1, fun a => by simp⟩

theorem comp_id (x : Fil L) : comp id lev_id x = x := Fil.ext (funext fun a => iSup_step_Ici x a)

theorem lev_indicator {U : Set ℝ} (hU : IsUpperSet U) : Lev (U.indicator 1) where
  mono a b h := by
    by_cases ha : a ∈ U
    · simp [ha, hU h ha]
    · rw [indicator_of_notMem ha]
      exact indicator_nonneg (by simp) b
  growth := ⟨1, fun a => by
    by_cases h : a ∈ U <;> simp [h, add_nonneg]⟩

theorem ind_iSup (x : Fil L) {U : Set ℝ} (hU : IsUpperSet U) :
    ind (⨆ b ∈ U, x.step b) = comp _ (lev_indicator hU) x := by
  ext a
  rw [comp_step]
  rcases le_or_gt a 0 with h₀ | h₀
  · have all : ∀ b, a ≤ U.indicator (1 : ℝ → ℝ) b := fun b => h₀.trans (indicator_nonneg (by simp) b)
    simp [ind_step_of_nonpos _ h₀, all, x.top]
  rcases le_or_gt a 1 with h₁ | h₁
  · have some : ∀ b, a ≤ U.indicator (1 : ℝ → ℝ) b ↔ b ∈ U := fun b => by
      by_cases h : b ∈ U <;> simp [h, h₁, h₀]
    simp only [ind_step_of_mem _ h₀ h₁, mem_ofPred_eq, some]
  · have none : ∀ b, ¬ a ≤ U.indicator (1 : ℝ → ℝ) b := fun b => by
      by_cases h : b ∈ U <;> simp [h, h₁, h₀]
    simp [ind_step_of_one_lt _ h₁, none]

end AbcFoundations.Fil.LovaszExtension
