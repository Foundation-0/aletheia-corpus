module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.JointLaws
public import AbcConjecture.Foundations.HadamardValuedLattices.FiltrationOperations

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations

namespace Fil
open HCone
variable {L : Type*} [RkLat L]

theorem jointLaw_addConst (x y : Fil L) (c : ℝ) :
    law2 (x.addConst c) y = (law2 x y).map fun p => (p.1 + c, p.2) :=
  jointLaw_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), addConst_step, ← jointLaw_Ici_prod_Ici]
    congr 1
    ext p
    simp [Prod.le_def]

private theorem measurable_cut (a : ℝ) {f g : ℝ × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g) :
    Measurable fun p : ℝ × ℝ => if a ≤ p.1 then f p else g p :=
  Measurable.ite (measurableSet_le measurable_const measurable_fst) hf hg

theorem jointLaw_ind_step (x y : Fil L) (a : ℝ) :
    law2 (ind (x.step a)) y = (law2 x y).map fun p => (if a ≤ p.1 then 1 else 0, p.2) :=
  jointLaw_unique _ _ fun c b => by
    rw [map_measureReal_apply ((measurable_cut a measurable_const measurable_const).prodMk measurable_snd)
      (measurableSet_Ici.prod measurableSet_Ici)]
    rcases le_or_gt c 0 with h₀ | h₀
    · rw [ind_step_of_nonpos _ h₀, top_inf_eq, ← jointLaw_univ_prod_Ici x y]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀, h₀.trans zero_le_one]
    rcases le_or_gt c 1 with h₁ | h₁
    · rw [ind_step_of_mem _ h₀ h₁, ← jointLaw_Ici_prod_Ici]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀.not_ge, h₁, Prod.le_def]
    · rw [ind_step_of_one_lt _ h₁, bot_inf_eq, RkLat.val_bot, ← measureReal_empty (μ := law2 x y)]
      congr 1
      ext p
      by_cases h : a ≤ p.1 <;> simp [h, h₀.not_ge, h₁.not_ge]

theorem mean_eq_fst (x y : Fil L) : x.mean = ∫ p, p.1 ∂law2 x y := by
  rw [mean, ← map_fst_jointLaw x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem mean_eq_snd (x y : Fil L) : y.mean = ∫ p, p.2 ∂law2 x y := by
  rw [mean, ← map_snd_jointLaw x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem integrable_fst (x y : Fil L) : Integrable (fun p : ℝ × ℝ => p.1) (law2 x y) :=
  (memLp_fst x y).integrable one_le_two
theorem integrable_snd (x y : Fil L) : Integrable (fun p : ℝ × ℝ => p.2) (law2 x y) :=
  (memLp_snd x y).integrable one_le_two
theorem integrable_fst_mul_snd (x y : Fil L) : Integrable (fun p : ℝ × ℝ => p.1 * p.2) (law2 x y) :=
  (memLp_fst x y).integrable_mul (memLp_snd x y)

theorem inner_addConst_left (x y : Fil L) (c : ℝ) : ip (x.addConst c) y = ip x y + c * y.mean := by
  rw [ip_eq_integral_law2, ip_eq_integral_law2, jointLaw_addConst, integral_map (by fun_prop) (by fun_prop), mean_eq_snd x y, ← integral_const_mul,
    ← integral_add (integrable_fst_mul_snd x y) ((integrable_snd x y).const_mul c)]
  simp only [add_mul]

theorem inner_addConst_right (x y : Fil L) (c : ℝ) : ip x (y.addConst c) = ip x y + c * x.mean := by
  rw [coneInner_comm, inner_addConst_left, coneInner_comm]

theorem zero_addConst (c : ℝ) : (0 : Fil L).addConst c = const c := by
  ext a; simp [zero_step, const_step]

theorem inner_const_left (c : ℝ) (y : Fil L) : ip (const c) y = c * y.mean := by
  rw [← zero_addConst, inner_addConst_left, coneInner_zero_left, zero_add]

theorem mean_addConst (x : Fil L) (c : ℝ) : (x.addConst c).mean = x.mean + c * mass L := by
  rw [mean_eq_fst _ x, jointLaw_addConst, integral_map (by fun_prop) (by fun_prop), mean_eq_fst x x,
    integral_add (integrable_fst x x) (integrable_const c), integral_const, jointLaw_univ, smul_eq_mul, mul_comm]

theorem mean_zero : (0 : Fil L).mean = 0 := by
  simpa [coneInner_zero_right] using (inner_const_left (L := L) 1 0).symm

theorem mean_const (c : ℝ) : (const c : Fil L).mean = c * mass L := by
  rw [← zero_addConst, mean_addConst, mean_zero, zero_add]

theorem mean_smul (t : ℝ≥0) (x : Fil L) : (t • x).mean = t * x.mean := by
  simpa [inner_const_left] using coneInner_smul_right t (const 1) x

theorem inner_indicator_step_eq_integral (x y : Fil L) (a : ℝ) : ip (ind (x.step a)) y = ∫ p, (if a ≤ p.1 then p.2 else 0) ∂law2 x y := by
  rw [ip_eq_integral_law2, jointLaw_ind_step, integral_map
    ((measurable_cut a measurable_const measurable_const).prodMk measurable_snd).aemeasurable (by fun_prop)]
  simp only [ite_mul, one_mul, zero_mul]

theorem ind_step_one (S : L) : (ind S).step 1 = S := ind_step_of_mem S one_pos le_rfl

theorem inner_indicator_step_indicator_step (x y : Fil L) (a b : ℝ) :
    ip (ind (x.step a)) (ind (y.step b)) = val (x.step a ⊓ y.step b) := by
  have hm : Measurable fun p : ℝ × ℝ => (p.2, if a ≤ p.1 then (1 : ℝ) else 0) :=
    measurable_snd.prodMk (measurable_cut a measurable_const measurable_const)
  have law : law2 y (ind (x.step a)) = (law2 x y).map fun p => (p.2, if a ≤ p.1 then 1 else 0) := by
    rw [jointLaw_swap, jointLaw_ind_step, Measure.map_map measurable_swap
      ((measurable_cut a measurable_const measurable_const).prodMk measurable_snd)]
    rfl
  rw [coneInner_comm, inner_indicator_step_eq_integral, law, integral_map hm.aemeasurable
    (measurable_cut b measurable_snd measurable_const).aestronglyMeasurable, ← jointLaw_Ici_prod_Ici,
    ← integral_indicator_one (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext p
  by_cases h : a ≤ p.1 <;> by_cases h' : b ≤ p.2 <;> simp [indicator, h, h', Prod.le_def]

theorem inner_indicator_indicator₂ (S T : L) : ip (ind S) (ind T) = val (S ⊓ T) := by
  simpa only [ind_step_one] using inner_indicator_step_indicator_step (ind S) (ind T) 1 1

theorem ind_top : ind (⊤ : L) = const 1 := by
  ext a; simp only [ind_step, const_step]; split_ifs with h h' <;> first | rfl | linarith

theorem ind_bot : ind (⊥ : L) = 0 := by
  ext a; simp only [ind_step, zero_step, ite_self]

theorem mean_ind (S : L) : (ind S).mean = val S := by
  simpa [ind_top, inner_const_left] using inner_indicator_indicator₂ ⊤ S

theorem nrm_ind_sq (S : L) : nrm (ind S) ^ 2 = val S := by rw [← coneInner_self, inner_indicator_indicator₂, inf_idem]

theorem nrm_sq_eq (x : Fil L) : nrm x ^ 2 = ∫ a, a ^ 2 ∂x.law := by
  have diag : law2 x x = x.law.map fun a => (a, a) := jointLaw_unique _ _ fun a b => by
    rw [map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici), ← x.anti.map_sup, ← law_Ici]
    congr 1
    ext p
    simp
  rw [← coneInner_self, ip_eq_integral_law2, diag, integral_map (by fun_prop) (by fun_prop)]
  simp only [sq]

theorem law_mapVal {L' : Type*} [RkLat L'] (f : L →o L') (hv) (ht) (x : Fil L) : (mapVal f hv ht x).law = x.law :=
  law_unique _ fun a => by rw [law_Ici, mapVal_step, hv]

theorem mean_mapVal {L' : Type*} [RkLat L'] (f : L →o L') (hv) (ht) (x : Fil L) :
    (mapVal f hv ht x).mean = x.mean := by rw [mean, law_mapVal, mean]

theorem dist_mapVal {L' : Type*} [RkLat L'] (f : L →o L') (hv) (ht) (hi : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (x y : Fil L) : dist (mapVal f hv ht x) (mapVal f hv ht y) = dist x y := by
  simp only [dist_def, ell, ValLat.rel, mapVal_step, ← hi, hv]

theorem dist_addConst (x y : Fil L) (c : ℝ) : dist (x.addConst c) (y.addConst c) = dist x y := by
  have shift : ∀ (x y : Fil L) r, ell (x.addConst c) (y.addConst c) r = ell x y r := fun x y r => by
    rw [ell, ell, ← integral_sub_right_eq_self (fun a => ValLat.rel (x.step a) (y.step (a - r))) c]
    simp only [addConst_step, sub_right_comm]
  simp only [dist_def, shift]

theorem ae_mem_range {x : Fil L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    ∀ᵐ a ∂x.law, a ∈ Icc (-R) R := by
  have low : ∀ᵐ a ∂x.law, a ∉ Iio (-R) := by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [law_Iio, h₁, mass, sub_self]
  have high : ∀ᵐ a ∂x.law, ∀ q : ℚ, R < q → a ∉ Ici (q : ℝ) := by
    refine ae_all_iff.2 fun q => ?_
    by_cases hq : R < q
    · have : x.law (Ici (q : ℝ)) = 0 := (measureReal_eq_zero_iff).1 (by rw [law_Ici, h₂ _ hq, RkLat.val_bot])
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 this] with a ha _ using ha
    · exact ae_of_all _ fun a h => absurd h hq
  filter_upwards [low, high] with a ha hb
  refine ⟨not_lt.1 ha, not_lt.1 fun h => ?_⟩
  obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn h
  exact hb q h₁ h₂.le

theorem nrm_sq_le_of_range {x : Fil L} {R : ℝ} (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥) :
    nrm x ^ 2 ≤ R ^ 2 * mass L := by
  rw [nrm_sq_eq, ← law_univ x, mul_comm, ← smul_eq_mul, ← integral_const]
  refine integral_mono_ae (memLp_law x).integrable_sq (integrable_const _) ?_
  filter_upwards [ae_mem_range h₁ h₂] with a ha using sq_le_sq' ha.1 ha.2

private theorem integrable_cut (x y : Fil L) (a b : ℝ) :
    Integrable (fun q : ℝ × ℝ × ℝ => if q.1 ≤ q.2.1 then q.2.2 else 0)
      ((volume.restrict (Ioc a b)).prod (law2 x y)) := by
  have bound : Integrable (fun q : ℝ × ℝ × ℝ => q.2.2) ((volume.restrict (Ioc a b)).prod (law2 x y)) :=
    (integrable_snd x y).comp_snd _
  refine bound.mono (Measurable.aestronglyMeasurable ?_) (ae_of_all _ fun q => ?_)
  · exact Measurable.ite (measurableSet_le measurable_fst (by fun_prop)) (by fun_prop) measurable_const
  · split_ifs <;> simp

theorem intervalIntegrable_inner_ind_step (x y : Fil L) (a b : ℝ) :
    IntervalIntegrable (fun c => ip (ind (x.step c)) y) volume a b := by
  simp only [inner_indicator_step_eq_integral]
  exact ⟨(integrable_cut x y a b).integral_prod_left, (integrable_cut x y b a).integral_prod_left⟩

theorem inner_eq_layerCake_integral {x : Fil L} {R : ℝ} (hR : 0 ≤ R) (h₁ : x.step (-R) = ⊤) (h₂ : ∀ a > R, x.step a = ⊥)
    (y : Fil L) : ip x y = -R * y.mean + ∫ a in -R..R, ip (ind (x.step a)) y := by
  have range : ∀ᵐ p ∂law2 x y, p.1 ∈ Icc (-R) R :=
    ae_of_ae_map measurable_fst.aemeasurable (by rw [map_fst_jointLaw]; exact ae_mem_range h₁ h₂)
  have inner : ∀ᵐ p ∂law2 x y, ∫ a in Ioc (-R) R, (if a ≤ p.1 then p.2 else 0) = p.1 * p.2 + R * p.2 := by
    filter_upwards [range] with p hp
    have : (fun a => if a ≤ p.1 then p.2 else 0) = (Iic p.1).indicator fun _ => p.2 := by
      ext a; simp [indicator]
    rw [this, setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, min_eq_right hp.2, setIntegral_const,
      Real.volume_real_Ioc_of_le hp.1, smul_eq_mul]
    ring
  simp only [inner_indicator_step_eq_integral]
  rw [intervalIntegral.integral_of_le (by linarith), integral_integral_swap (integrable_cut x y (-R) R),
    integral_congr_ae inner, integral_add (integrable_fst_mul_snd x y) ((integrable_snd x y).const_mul R),
    integral_const_mul, ← mean_eq_snd, ← ip_eq_integral_law2]
  ring

end Fil

end AbcFoundations
