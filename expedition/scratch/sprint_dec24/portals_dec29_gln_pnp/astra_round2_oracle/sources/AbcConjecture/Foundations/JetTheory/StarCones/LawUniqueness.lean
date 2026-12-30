module

public import AbcConjecture.Foundations.JetTheory.Bands.Kinks

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory

section Periodic
variable {w c : ℝ → ℝ} (hw : Continuous w) (hper : Function.Periodic w 1) (hc : Measurable c)
  (m m' : Measure ℝ) [IsFiniteMeasure m] [IsFiniteMeasure m']
include hw hper

private theorem exists_bound : ∃ C, ∀ x, ‖w x‖ ≤ C := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (hper.isBounded_of_continuous one_ne_zero hw)
  exact ⟨C, fun x => hC _ ⟨x, rfl⟩⟩

include hc
private theorem continuous_shift : Continuous fun u => ∫ μ, w (c μ - u) ∂m := by
  obtain ⟨C, hC⟩ := exists_bound hw hper
  refine continuous_of_dominated (bound := fun _ => C) (fun u => ?_) (fun u => ae_of_all _ fun μ => hC _)
    (integrable_const C) (ae_of_all _ fun μ => by fun_prop)
  exact (hw.measurable.comp (hc.sub_const u)).aestronglyMeasurable

private theorem integral_shift (a : ℝ) :
    ∫ u in a..a + 1, ∫ μ, w (c μ - u) ∂m = m.real Set.univ * ∫ t in (0 : ℝ)..0 + 1, w t := by
  obtain ⟨C, hC⟩ := exists_bound hw hper
  have inner : ∀ μ, ∫ u in a..a + 1, w (c μ - u) = ∫ t in (0 : ℝ)..0 + 1, w t := fun μ => by
    rw [intervalIntegral.integral_comp_sub_left, ← hper.intervalIntegral_add_eq (c μ - (a + 1))]
    congr 1
    ring
  have : IsFiniteMeasure (volume.restrict (Set.uIoc a (a + 1))) :=
    isFiniteMeasure_restrict.2 measure_Ioc_lt_top.ne
  rw [intervalIntegral_integral_swap]
  · simp only [inner, integral_const, smul_eq_mul]
  · refine Integrable.of_bound ?_ C (ae_of_all _ fun q => hC _)
    exact (hw.measurable.comp ((hc.comp measurable_snd).sub measurable_fst)).aestronglyMeasurable

private theorem shift_eq_of_le (hm : m Set.univ = m' Set.univ)
    (h : ∀ u, ∫ μ, w (c μ - u) ∂m ≤ ∫ μ, w (c μ - u) ∂m') (u : ℝ) :
    ∫ μ, w (c μ - u) ∂m = ∫ μ, w (c μ - u) ∂m' := by
  by_contra hne
  have lt := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (lt_add_one u)
    (continuous_shift hw hper hc m).continuousOn (continuous_shift hw hper hc m').continuousOn (fun x _ => h x)
    ⟨u, ⟨le_rfl, (lt_add_one u).le⟩, (h u).lt_of_ne hne⟩
  rw [integral_shift hw hper hc, integral_shift hw hper hc, Measure.real, Measure.real, hm] at lt
  exact lt_irrefl _ lt
end Periodic

variable {p : ℕ} [Fact p.Prime]
private def kern (p : ℕ) (t : ℝ) : ℝ := 2 * ((p + 1) / 2 - (p : ℝ) ^ Int.fract t) ^ 2

private theorem continuous_kern : Continuous (kern p) := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  refine ContinuousOn.comp_fract'' (f := fun t : ℝ => 2 * ((p + 1) / 2 - (p : ℝ) ^ t) ^ 2)
    (Continuous.continuousOn ?_) ?_
  · have := Real.continuous_const_rpow hp.ne'
    fun_prop
  · simp only [Real.rpow_zero, Real.rpow_one]
    ring

omit [Fact p.Prime] in
private theorem periodic_kern : Function.Periodic (kern p) 1 := fun t => by
  rw [kern, kern, Int.fract_add_one]

private theorem kernel_eq {l μ : ℝ} (hl : 0 < l) (hμ : 0 < μ) :
    2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 =
      l ^ 2 * kern p (Real.logb p μ - Real.logb p l) := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hp₀ : (0 : ℝ) < p := zero_lt_one.trans hp
  have fr : Int.fract (Real.logb p μ - Real.logb p l) =
      Real.logb p μ - Real.logb p l + (⌈Real.logb p (l / μ)⌉ : ℤ) := by
    rw [Int.fract, Real.logb_div hl.ne' hμ.ne', ← neg_sub (Real.logb p l), Int.floor_neg]
    push_cast
    ring
  rw [kern, fr, Real.rpow_add hp₀, Real.rpow_sub hp₀, Real.rpow_logb hp₀ hp.ne' hμ, Real.rpow_logb hp₀ hp.ne' hl,
    Real.rpow_intCast]
  field_simp

private theorem integral_kernel_eq {m : Measure ℝ} (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) {l : ℝ} (hl : 0 < l) :
    ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m =
      l ^ 2 * ∫ μ, kern p (Real.logb p μ - Real.logb p l) ∂m := by
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [mem_ae_iff.2 h] with μ hμ using kernel_eq hl (zero_lt_one.trans_le hμ.1)

theorem measure_eq_of_profileDefectIntegral_le {m m' : Measure ℝ} [IsFiniteMeasure m] [IsFiniteMeasure m']
    (h : m (Set.Ico 1 (p : ℝ))ᶜ = 0) (h' : m' (Set.Ico 1 (p : ℝ))ᶜ = 0) (hm : m Set.univ = m' Set.univ)
    (le : ∀ l : ℝ≥0, 0 < l → ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m ≤
      ∫ μ, 2 * ((p + 1) * l / 2 - μ * (p : ℝ) ^ ⌈Real.logb p (l / μ)⌉) ^ 2 ∂m') : m = m' := by
  have hp : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have hp₀ : (0 : ℝ) < p := zero_lt_one.trans hp
  have hlog : Measurable (Real.logb p) := Real.measurable_log.div_const _
  have key := shift_eq_of_le (continuous_kern (p := p)) periodic_kern hlog m m' hm fun u => by
    have pos : 0 < (p : ℝ) ^ u := Real.rpow_pos_of_pos hp₀ u
    have := le (NNReal.mk _ pos.le) pos
    rw [NNReal.coe_mk, integral_kernel_eq h pos, integral_kernel_eq h' pos, Real.logb_rpow hp₀ hp.ne'] at this
    exact le_of_mul_le_mul_left this (by positivity)
  refine measure_eq_of_profileDefectIntegral h h' fun l hl => ?_
  have hl' : (0 : ℝ) < l := hl
  simp only [BoundedBorelProfile.profileDefectIntegral, BoundedBorelProfile.const, BoundedBorelProfile.ceilAt, hl'.ne', ite_false]
  rw [integral_kernel_eq h hl', integral_kernel_eq h' hl', key]

end AbcFoundations.JetTheory
