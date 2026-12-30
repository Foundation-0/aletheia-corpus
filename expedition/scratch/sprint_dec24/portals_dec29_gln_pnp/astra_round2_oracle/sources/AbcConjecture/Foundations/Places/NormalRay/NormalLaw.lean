module

public import AbcConjecture.Foundations.Places.JoinDegree.Defs
public import AbcConjecture.Foundations.Preliminaries.ProbabilityLemmas.NormalExcess
import AbcConjecture.Foundations.Preliminaries.Probability.TailIntegral

@[expose] public section

open MeasureTheory Filter Topology ProbabilityTheory Set
noncomputable section
namespace AbcFoundations

private theorem integrable_mul (d : ℝ) : Integrable (fun z => d * z) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal 1).integrable le_rfl |>.const_mul d

private theorem integrable_excess (d ϑ : ℝ) : Integrable (fun z => max (d * z - ϑ) 0) (gaussianReal 0 1) :=
  ((integrable_mul d).sub (integrable_const ϑ)).sup (integrable_const 0)

theorem normalExcess_mul {d : ℝ} (hd : 0 ≤ d) (ϑ : ℝ) : normalExcess d (d * ϑ) = d * normalExcess 1 ϑ := by
  simp only [normalExcess, ← integral_const_mul, mul_max_of_nonneg _ _ hd, one_mul, mul_sub, mul_zero]

theorem integral_normalExcess {d : ℝ} (hd : 0 ≤ d) :
    ∫ r in Ioi (0 : ℝ), normalExcess d r = d ^ 2 * ∫ r in Ioi (0 : ℝ), normalExcess 1 r := by
  rcases hd.eq_or_lt with rfl | hd
  · rw [setIntegral_eq_zero_of_forall_eq_zero fun r hr => by simp [normalExcess, le_of_lt hr]]
    simp
  · have := integral_comp_mul_left_Ioi (normalExcess d) 0 hd
    simp only [normalExcess_mul hd.le, integral_const_mul, mul_zero, smul_eq_mul] at this
    rw [sq, mul_assoc, this, mul_inv_cancel_left₀ hd.ne']

theorem tendsto_normalExcess_sub (d β : ℝ) {φ : ℝ} (hφ : 0 ≤ φ) :
    Tendsto (fun ξ => normalExcess (ξ * d) (ξ * β - φ) - normalExcess (ξ * d) (ξ * β)) atTop
      (𝓝 (φ * normalTail d β)) := by
  have hm : MeasurableSet {z : ℝ | β ≤ d * z} := measurableSet_le measurable_const (by fun_prop)
  simp only [normalExcess, ← integral_sub (integrable_excess _ _) (integrable_excess _ _)]
  rw [normalTail, mul_comm φ, ← smul_eq_mul, ← integral_indicator_const φ hm]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => φ) (.of_forall fun ξ => ?_)
    (.of_forall fun ξ => .of_forall fun z => ?_) (integrable_const φ) (.of_forall fun z => ?_)
  · exact ((integrable_excess _ _).sub (integrable_excess _ _)).aestronglyMeasurable
  · refine (abs_max_sub_max_le_abs _ _ _).trans_eq ?_
    rw [show ξ * d * z - (ξ * β - φ) - (ξ * d * z - ξ * β) = φ by ring, abs_of_nonneg hφ]
  · refine tendsto_const_nhds.congr' ?_
    by_cases h : β ≤ d * z
    · filter_upwards [eventually_ge_atTop 0] with ξ hξ
      have := mul_le_mul_of_nonneg_left h hξ
      rw [indicator_of_mem (show z ∈ {z | β ≤ d * z} from h), max_eq_left (by linarith), max_eq_left (by linarith)]
      ring
    · filter_upwards [(tendsto_id.atTop_mul_const (sub_pos.2 (not_le.1 h))).eventually_ge_atTop φ] with ξ hξ
      rw [id] at hξ
      rw [indicator_of_notMem (show z ∉ {z | β ≤ d * z} from h), max_eq_right (by linarith),
        max_eq_right (by linarith), sub_self]

theorem normalTail_zero (β : ℝ) : normalTail 0 β = if β ≤ 0 then 1 else 0 := by
  split_ifs with h <;> simp [normalTail, h]

theorem integrable_normalTail_sub (d : ℝ) : Integrable fun b => normalTail d b - if b < 0 then (1 : ℝ) else 0 :=
  integrable_tail_sub (by fun_prop) (integrable_mul d)

theorem integral_normalTail_sub (d : ℝ) : ∫ b, (normalTail d b - if b < 0 then (1 : ℝ) else 0) = 0 := by
  refine (integral_tail_sub (by fun_prop) (integrable_mul d)).trans ?_
  rw [integral_const_mul, integral_id_gaussianReal, mul_zero]

end AbcFoundations
