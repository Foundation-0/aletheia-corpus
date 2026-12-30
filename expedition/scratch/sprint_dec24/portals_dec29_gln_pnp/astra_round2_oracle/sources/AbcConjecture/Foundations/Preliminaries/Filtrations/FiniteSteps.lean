module

public import AbcConjecture.Foundations.Preliminaries.Filtrations.StepAdditivity

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations

section Chain
variable {α : Type*} [PartialOrder α] {s : ℝ → α} (anti : Antitone s) (fin : (range s).Finite)
include anti fin

theorem measurable_comp_chain {β : Type*} [MeasurableSpace β] (χ : α → β) : Measurable fun a => χ (s a) :=
  fun t _ => by
    have : (fun a => χ (s a)) ⁻¹' t = ⋃ S ∈ range s ∩ χ ⁻¹' t, s ⁻¹' {S} := by ext; simp
    rw [this]
    exact (fin.subset inter_subset_left).measurableSet_biUnion fun S _ =>
      (ordConnected_singleton.preimage_anti anti).measurableSet

theorem integrable_comp_chain {T B : α} {lo hi : ℝ} (low : ∀ a ≤ lo, s a = T) (high : ∀ a ≥ hi, s a = B)
    (χ : α → ℝ) (h₀ : χ B = 0) : Integrable fun a => χ (s a) - if a ≤ 0 then χ T else 0 := by
  obtain ⟨C, hC⟩ := (fin.image fun S => |χ S|).bddAbove
  have meas : Measurable fun a => χ (s a) - if a ≤ 0 then χ T else 0 :=
    (measurable_comp_chain anti fin χ).sub (Measurable.ite measurableSet_Iic measurable_const measurable_const)
  have bounded : IntegrableOn (fun a => χ (s a) - if a ≤ 0 then χ T else 0) (Icc (min lo 0) (max hi 1)) :=
    Measure.integrableOn_of_bounded (M := C + |χ T|) measure_Icc_lt_top.ne meas.aestronglyMeasurable
      (.of_forall fun a => (abs_sub _ _).trans
        (add_le_add (hC ⟨_, mem_range_self a, rfl⟩) (by split_ifs <;> simp)))
  refine bounded.integrable_of_forall_notMem_eq_zero fun a ha => ?_
  rcases not_and_or.1 ha with h | h
  · rw [not_le, lt_min_iff] at h
    rw [low a h.1.le, ite_eq_left h.2.le, sub_self]
  · rw [not_le, max_lt_iff] at h
    rw [high a h.1.le, ite_eq_right (by linarith [h.2]), h₀, sub_self]
end Chain

namespace Fil
open HCone ValLat
variable {L : Type*} [RkLat L]

theorem choquet_eq_integral {deg : L → ℝ} {x : Fil L}
    (int : Integrable fun a => deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) :
    choquet deg x = ∫ a, (deg (x.step a) - if a ≤ 0 then deg ⊤ else 0) := by
  rw [← integral_add_compl measurableSet_Ioi int, compl_Ioi, choquet]
  congr 1
  · exact setIntegral_congr_fun measurableSet_Ioi fun a ha => by simp [(mem_Ioi.1 ha).not_ge]
  · exact setIntegral_congr_fun measurableSet_Iic fun a ha => by simp [mem_Iic.1 ha]

theorem Within.integral_le {x : Fil L} {R : ℝ} (hR : Within x R) (h₀R : 0 ≤ R) (hx : (range x.step).Finite)
    (χ : L → ℝ) (h₀ : χ ⊥ = 0) (h₁ : χ ⊤ = 0) {c : ℝ} (h : ∀ a, χ (x.step a) ≤ c) :
    ∫ a, χ (x.step a) ≤ 2 * R * c := by
  have int : Integrable ((Ioc (-R) R).indicator fun _ : ℝ => c) :=
    (integrableOn_const measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc
  refine (integral_mono (integrable_comp_step hx χ h₀ h₁) int fun a => ?_).trans_eq ?_
  · by_cases ha : a ∈ Ioc (-R) R
    · rw [indicator_of_mem ha]; exact h a
    · rw [indicator_of_notMem ha]
      rcases not_and_or.1 ha with h' | h'
      · rw [hR.low a (not_lt.1 h'), h₁]
      · rw [hR.high a (not_le.1 h'), h₀]
  · rw [integral_indicator_const _ measurableSet_Ioc, Real.volume_real_Ioc_of_le (by linarith), smul_eq_mul]
    ring

theorem tendsto_integral_step {ι : Type*} {l : Filter ι} {x : Fil L} (hx : (range x.step).Finite) (χ : ι → L → ℝ)
    (h₀ : ∀ i, χ i ⊥ = 0) (h₁ : ∀ i, χ i ⊤ = 0) (lim : ∀ S, Tendsto (χ · S) l (𝓝 0)) :
    Tendsto (fun i => ∫ a, χ i (x.step a)) l (𝓝 0) := by
  obtain ⟨R, hR⟩ := exists_within hx
  have bound : Tendsto (fun i => 2 * (R : ℝ) * ∑ S ∈ hx.toFinset, |χ i S|) l (𝓝 0) := by
    simpa using (tendsto_finsetSum hx.toFinset fun S _ => (lim S).abs).const_mul (2 * (R : ℝ))
  refine squeeze_zero_norm (fun i => norm_integral_le_integral_norm _ |>.trans ?_) bound
  exact hR.integral_le R.coe_nonneg hx (fun S => |χ i S|) (by simp [h₀]) (by simp [h₁]) fun a =>
    Finset.single_le_sum (f := fun S => |χ i S|) (fun _ _ => abs_nonneg _) (hx.mem_toFinset.2 (mem_range_self a))

section MapVal
variable {L' : Type*} [RkLat L'] {ι : Type*} {l : Filter ι} (f : ι → L →o L') (hv : ∀ i a, val (f i a) = val a)
  (ht : ∀ i, f i ⊤ = ⊤) (lim : ∀ S T, Tendsto (fun i => val (f i S ⊓ f i T)) l (𝓝 (val (S ⊓ T))))
include lim

private theorem tendsto_inner_ind_mapVal_sub (S : L) {y : Fil L} (hy : (range y.step).Finite) :
    Tendsto (fun i => ip (ind (f i S)) (mapVal (f i) (hv i) (ht i) y) - ip (ind S) y) l (𝓝 0) := by
  refine (tendsto_integral_step hy (fun i T => val (f i S ⊓ f i T) - val (S ⊓ T)) (fun i => ?_) (fun i => ?_)
    fun T => by simpa using (lim S T).sub_const (val (S ⊓ T))).congr fun i => ?_
  · simp [map_bot_of_val (f i) (hv i), RkLat.val_bot]
  · simp [ht, hv]
  · rw [inner_ind_eq_integral₂, inner_ind_eq_integral₂, ← integral_sub (integrable_val_inf_step _ _)
      (integrable_val_inf_step _ _)]
    simp only [mapVal_step, hv, sub_sub_sub_cancel_right]

private theorem tendsto_inner_mapVal_sub_of_finite {x y : Fil L} (hx : (range x.step).Finite) (hy : (range y.step).Finite) :
    Tendsto (fun i => ip (mapVal (f i) (hv i) (ht i) x) (mapVal (f i) (hv i) (ht i) y) - ip x y) l (𝓝 0) := by
  refine (tendsto_integral_step hx (fun i S => ip (ind (f i S)) (mapVal (f i) (hv i) (ht i) y) - ip (ind S) y)
    (fun i => ?_) (fun i => ?_) fun S => tendsto_inner_ind_mapVal_sub f hv ht lim S hy).congr fun i => ?_
  · simp [map_bot_of_val (f i) (hv i), ind_bot]
  · simp [ht, inner_ind_top₂, mean_mapVal]
  · rw [inner_eq_integral_steps₂, inner_eq_integral_steps₂, ← integral_sub (integrable_layer _ _) (integrable_layer _ _)]
    simp only [mapVal_step, mean_mapVal, sub_sub_sub_cancel_right]

theorem tendsto_inner_mapVal (x y : Fil L) :
    Tendsto (fun i => ip (mapVal (f i) (hv i) (ht i) x) (mapVal (f i) (hv i) (ht i) y)) l (𝓝 (ip x y)) := by
  have nrm_eq : ∀ i z, nrm (mapVal (f i) (hv i) (ht i) z) = nrm z := fun i z => (inner_le_mapVal _ _ _ z z).2
  have short : ∀ i z z', dist (mapVal (f i) (hv i) (ht i) z) (mapVal (f i) (hv i) (ht i) z') ≤ dist z z' :=
    fun i z z' => by simpa using (mapVal_lip (f i) (hv i) (ht i)).dist_le_mul z z'
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨x', -, hx', -, dx⟩ := exists_finite_near x (ε := ε / 5 / (nrm y + 1)) (by have := nrm_nonneg y; positivity)
  obtain ⟨y', -, hy', -, dy⟩ := exists_finite_near y (ε := ε / 5 / (nrm x' + 1)) (by have := nrm_nonneg x'; positivity)
  rw [lt_div_iff₀ (by have := nrm_nonneg y; positivity)] at dx
  rw [lt_div_iff₀ (by have := nrm_nonneg x'; positivity)] at dy
  filter_upwards [Metric.tendsto_nhds.1 (tendsto_inner_mapVal_sub_of_finite f hv ht lim hx' hy') (ε / 5) (by positivity)]
    with i hi
  have h₁ := abs_coneInner_sub_le y x x'
  have h₂ := abs_coneInner_sub_le x' y y'
  have h₃ := (abs_coneInner_sub_le (mapVal (f i) (hv i) (ht i) y) _ _).trans
    (mul_le_mul_of_nonneg_left (short i x x') (nrm_nonneg _))
  have h₄ := (abs_coneInner_sub_le (mapVal (f i) (hv i) (ht i) x') _ _).trans
    (mul_le_mul_of_nonneg_left (short i y y') (nrm_nonneg _))
  rw [nrm_eq] at h₃ h₄
  rw [coneInner_comm y, coneInner_comm y] at h₁
  rw [coneInner_comm (mapVal (f i) (hv i) (ht i) y), coneInner_comm (mapVal (f i) (hv i) (ht i) y)] at h₃
  rw [Real.dist_eq, abs_lt] at hi ⊢
  rw [abs_le] at h₁ h₂ h₃ h₄
  constructor <;> linarith [dist_nonneg (x := x) (y := x'), dist_nonneg (x := y) (y := y')]
end MapVal

end Fil
end AbcFoundations
