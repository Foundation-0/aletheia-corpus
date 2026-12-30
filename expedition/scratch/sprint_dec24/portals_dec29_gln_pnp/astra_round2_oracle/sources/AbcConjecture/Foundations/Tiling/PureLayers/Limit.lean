module

public import AbcConjecture.Foundations.Tiling.PureLayers.ColumnSums
public import AbcConjecture.Foundations.Preliminaries.Filtrations.JointLaws

@[expose] public section

open Set Filter Topology MeasureTheory
open scoped NNReal ENNReal
noncomputable section
namespace AbcFoundations.Tiling.PureLayers
open PP PP.Sub

theorem integrableOn_defect {L : Type*} [RkLat L] (x : Fil L) (c : ℝ) :
    IntegrableOn (fun a => mass L - val (x.step a)) (Iio c) := by
  have mono : Monotone fun a => mass L - val (x.step a) :=
    fun a b h => sub_le_sub_left (Fil.val_mono (x.anti h)) _
  have far : IntegrableOn (fun a => mass L - val (x.step a)) (Iio (-1)) := by
    refine Integrable.mono (x.sqNeg.mono_set (Iio_subset_Iio (by norm_num : (-1 : ℝ) ≤ 0)))
      mono.measurable.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
    rw [norm_mul]
    refine le_mul_of_one_le_left (norm_nonneg _) ?_
    rw [Real.norm_eq_abs, abs_of_neg (ha.trans (by norm_num))]
    linarith [mem_Iio.1 ha]
  refine (far.union ((mono.monotoneOn (Icc (-1) c)).integrableOn_isCompact isCompact_Icc)).mono_set fun a ha => ?_
  exact (lt_or_ge a (-1)).imp id fun h => ⟨h, le_of_lt ha⟩

theorem length_top_sub_length_colSpan_le {M : FiniteLengthSystem.{0} ℚ} {σ κ : Type} [Fintype σ] [DecidableEq σ] (v : Matrix σ κ ℤ)
    (U : κ → M.Sub Unit) (e : σ → κ) (he : ∀ j j', v j' (e j) = if j' = j then 1 else 0) :
    FiniteLengthSystem.lg (⊤ : M.Sub σ) - FiniteLengthSystem.lg (colSpan v U) ≤ ∑ j, (M.mass - FiniteLengthSystem.lg (U (e j))) := by
  have top : (⊤ : M.Sub σ) = cols 1 fun _ : σ => ⊤ := by
    rw [cols_one]
    exact ext_mem fun x => iff_of_true (mem_top _) (Sub.mem_pow.2 fun _ => mem_top _)
  have le : M.rel (⊤ : M.Sub σ) (colSpan v U) ≤ ∑ j, M.rel ⊤ (U (e j)) := by
    rw [top]
    refine rel_cols_le M.toPreLen 1 _ _ fun j => le_trans (le_of_eq ?_)
      (le_iSup (fun i => col (fun j => (v j i : ℚ)) (U i)) (e j))
    congr 1
    funext j'
    simp [he, Matrix.one_apply]
  rw [← FiniteLengthSystem.toReal_rel_of_le le_top]
  refine (ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun j _ => FiniteLengthSystem.rel_ne_top _ _) le).trans (le_of_eq ?_)
  rw [ENNReal.toReal_sum fun j _ => FiniteLengthSystem.rel_ne_top _ _]
  exact Finset.sum_congr rfl fun j _ => FiniteLengthSystem.toReal_rel_of_le le_top

section real
variable {f : ℝ → ℝ} {m : ℝ}

theorem integral_weight_neg {a : ℝ} (ha : 0 < a) (m : ℝ) :
    (Integrable fun β => Real.exp (a * β) * if β < 0 then m else 0) ∧
      a * ∫ β, (Real.exp (a * β) * if β < 0 then m else 0) = m := by
  have e : (fun β => Real.exp (a * β) * if β < 0 then m else 0) =
      (Iio 0).indicator fun β => Real.exp (a * β) * m := by
    funext β; simp [indicator]
  rw [e, integral_indicator measurableSet_Iio, integral_mul_const, ← integral_Iic_eq_integral_Iio,
    integral_exp_mul_Iic ha]
  refine ⟨IntegrableOn.integrable_indicator (((integrableOn_exp_mul_Iic ha 0).mono_set
    Iio_subset_Iic_self).mul_const m) measurableSet_Iio, ?_⟩
  rw [mul_zero, Real.exp_zero]
  field_simp

theorem tendsto_excess (hf : Measurable f) (h₀ : ∀ β, 0 ≤ f β) (hm : ∀ β, f β ≤ m)
    (high : Integrable fun β => Real.exp β * f β) (low : IntegrableOn (fun β => m - f β) (Iio 0)) :
    Tendsto (fun L : ℕ => ∫ β, Real.exp (1 / L * β) * (f β - if β < 0 then m else 0)) atTop
      (𝓝 (∫ β, (f β - if β < 0 then m else 0))) := by
  refine tendsto_integral_filter_of_dominated_convergence
    (fun β => Real.exp β * f β + (Iio 0).indicator (fun β => m - f β) β) (.of_forall fun L => ?_)
    ((eventually_ge_atTop 1).mono fun L hL => .of_forall fun β => ?_)
    (high.add (low.integrable_indicator measurableSet_Iio)) (.of_forall fun β => ?_)
  · exact (Measurable.mul (by fun_prop)
      (hf.sub (.ite measurableSet_Iio measurable_const measurable_const))).aestronglyMeasurable
  · have hL' : (1 : ℝ) ≤ L := Nat.one_le_cast.2 hL
    have ha : (1 / L : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hL'
    have ha₀ : (0 : ℝ) ≤ 1 / L := by positivity
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs]
    by_cases hβ : β < 0
    · rw [ite_eq_left hβ, indicator_of_mem (mem_Iio.2 hβ), abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (hm β))]
      refine le_add_of_nonneg_of_le (mul_nonneg (Real.exp_pos _).le (h₀ β))
        (mul_le_of_le_one_left (sub_nonneg.2 (hm β)) ?_)
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos ha₀ hβ.le)
    · rw [ite_eq_right hβ, indicator_of_notMem (by simpa using hβ), sub_zero, add_zero, abs_of_nonneg (h₀ β)]
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_of_le_one_left (not_lt.1 hβ) ha)) (h₀ β)
  · simpa using (((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).mul_const β).rexp.mul_const
      (f β - if β < 0 then m else 0))

theorem tendsto_log {J : ℕ → ℝ} {J₀ : ℝ} (hm : 0 < m) (hJ : Tendsto J atTop (𝓝 J₀)) :
    Tendsto (fun L : ℕ => m * (L * (Real.log (m + 1 / L * J L) - Real.log m))) atTop (𝓝 J₀) := by
  have small : Tendsto (fun L : ℕ => 1 / (L : ℝ) * J L / m) atTop (𝓝 0) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).mul hJ).div_const m
  have scaled : Tendsto (fun L : ℕ => L * (1 / (L : ℝ) * J L / m)) atTop (𝓝 (J₀ / m)) := by
    refine (hJ.div_const m).congr' ((eventually_gt_atTop 0).mono fun L hL => ?_)
    have : (0 : ℝ) < L := Nat.cast_pos.2 hL
    field_simp
  have lim := (Real.tendsto_nat_mul_log_one_add_of_tendsto scaled).const_mul m
  rw [mul_div_cancel₀ _ hm.ne'] at lim
  refine lim.congr' ((small.eventually_const_lt (by norm_num : (-1 : ℝ) < 0)).mono fun L hL => ?_)
  have e : m + 1 / L * J L = m * (1 + 1 / L * J L / m) := by field_simp
  beta_reduce
  rw [e, Real.log_mul hm.ne' (by linarith), add_sub_cancel_left]

theorem tendsto_of_value {V : ℝ → ℝ} (hf : Measurable f) (h₀ : ∀ β, 0 ≤ f β) (hm : ∀ β, f β ≤ m)
    (hV : ∀ a > 0, (Integrable fun β => Real.exp (a * β) * f β) ∧ V a = ∫ β, a * Real.exp (a * β) * f β)
    (low : IntegrableOn (fun β => m - f β) (Iio 0)) :
    Tendsto (fun L : ℕ => m * (L * (Real.log (V (1 / L)) - Real.log m))) atTop
      (𝓝 (∫ β, (f β - if β < 0 then m else 0))) := by
  rcases ((h₀ 0).trans (hm 0)).eq_or_lt with rfl | hm₀
  · simp [fun β => le_antisymm (hm β) (h₀ β)]
  have value : ∀ a > 0, V a = m + a * ∫ β, Real.exp (a * β) * (f β - if β < 0 then m else 0) := fun a ha => by
    simp only [mul_sub, (hV a ha).2, mul_assoc]
    rw [integral_sub (hV a ha).1 (integral_weight_neg ha m).1, integral_const_mul, mul_sub,
      (integral_weight_neg ha m).2, add_sub_cancel]
  refine (tendsto_log hm₀ (tendsto_excess hf h₀ hm (by simpa using (hV 1 one_pos).1) low)).congr'
    ((eventually_gt_atTop 0).mono fun L hL => ?_)
  have : (0 : ℝ) < L := Nat.cast_pos.2 hL
  beta_reduce
  rw [value _ (by positivity)]
end real

end AbcFoundations.Tiling.PureLayers
