import Conjectures.RiveroTailOscillation.Model
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Exponential moments of the skeleton

The variables `ctrl i ω = e^(S_i) (1 + w_i)` dominate the terms of both functionals of the path.
`early s` is their sum over the indices up to and including that of the first label outside `s`. Its
moments of order `z ∈ (0, 1]` are bounded by a geometric series.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace RiveroTailOscillation

noncomputable section

lemma lintegral_exp_mean : ∫⁻ w, ENNReal.ofReal w ∂expMeasure 1 = 1 := by
  have hd : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  have hm : Measurable (exponentialPDF 1) := by unfold exponentialPDF; fun_prop
  have hG := Real.Gamma_eq_integral (s := 2) (by norm_num)
  have hI := Real.GammaIntegral_convergent (s := 2) (by norm_num)
  rw [show Real.Gamma 2 = 1 by simp] at hG
  rw [hd, lintegral_withDensity_eq_lintegral_mul _ hm ENNReal.measurable_ofReal,
    ← lintegral_add_compl _ (measurableSet_Ioi (a := (0 : ℝ)))]
  have h1 : ∫⁻ w in Ioi (0 : ℝ), (exponentialPDF 1 * fun w ↦ ENNReal.ofReal w) w = 1 := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    conv_rhs => rw [hG]
    rw [ofReal_integral_eq_lintegral_ofReal hI]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun w hw ↦ ?_
      have hw' : (0 : ℝ) ≤ w := le_of_lt hw
      rw [Pi.mul_apply, exponentialPDF_of_nonneg hw', ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      norm_num
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with w hw
      have hw' : (0 : ℝ) ≤ w := le_of_lt hw
      simp only [Pi.zero_apply]; positivity
  have h2 : ∫⁻ w in (Ioi (0 : ℝ))ᶜ, (exponentialPDF 1 * fun w ↦ ENNReal.ofReal w) w = 0 := by
    rw [setLIntegral_congr_fun measurableSet_Ioi.compl (g := fun _ ↦ 0), lintegral_zero]
    intro w hw
    simp only [mem_compl_iff, mem_Ioi, not_lt] at hw
    simp [ENNReal.ofReal_of_nonpos hw]
  rw [h1, h2, add_zero]

lemma lintegral_one_add_wait : ∫⁻ ω, (1 + ENNReal.ofReal (ω 0).1) ∂law = 2 := by
  rw [lintegral_wait (f := fun w ↦ 1 + ENNReal.ofReal w) (by fun_prop),
    lintegral_add_left measurable_const, lintegral_exp_mean]
  simp; norm_num

/-- The common bound for the `i`-th terms of the two functionals. -/
def ctrl (i : ℕ) (ω : Sample) : ℝ≥0∞ := ex (walk i ω) * (1 + ENNReal.ofReal (ω i).1)

/-- The indicator that the first `i` labels lie in `s`. -/
def before (s : Set ℕ) (i : ℕ) (ω : Sample) : ℝ≥0∞ :=
  ∏ l ∈ Finset.range i, s.indicator 1 (ω l).2

/-- The sum of the control terms up to and including the first label outside `s`. -/
def early (s : Set ℕ) (ω : Sample) : ℝ≥0∞ := ∑' i, before s i ω * ctrl i ω

@[fun_prop] lemma measurable_ctrl (i : ℕ) : Measurable (ctrl i) := by unfold ctrl; fun_prop

@[fun_prop] lemma measurable_before (s : Set ℕ) (i : ℕ) : Measurable (before s i) :=
  Finset.measurable_fun_prod _ fun l _ ↦
    (measurable_of_countable (s.indicator 1)).comp (measurable_snd.comp (measurable_pi_apply l))

@[fun_prop] lemma measurable_early (s : Set ℕ) : Measurable (early s) :=
  Measurable.tsum fun i ↦ (measurable_before s i).mul (measurable_ctrl i)

lemma before_eq_one {s : Set ℕ} {i : ℕ} {ω : Sample} (h : ∀ l < i, (ω l).2 ∈ s) :
    before s i ω = 1 :=
  Finset.prod_eq_one fun l hl ↦ by simp [h l (Finset.mem_range.1 hl)]

lemma before_eq_zero {s : Set ℕ} {i : ℕ} {ω : Sample} (h : ¬ ∀ l < i, (ω l).2 ∈ s) :
    before s i ω = 0 := by
  push Not at h
  obtain ⟨l, hl, hs⟩ := h
  exact Finset.prod_eq_zero (Finset.mem_range.2 hl) (by simp [hs])

lemma before_le_one (s : Set ℕ) (i : ℕ) (ω : Sample) : before s i ω ≤ 1 := by
  by_cases h : ∀ l < i, (ω l).2 ∈ s
  · rw [before_eq_one h]
  · rw [before_eq_zero h]; exact zero_le_one

lemma before_univ (i : ℕ) (ω : Sample) : before univ i ω = 1 :=
  before_eq_one fun _ _ ↦ mem_univ _

lemma before_splice (s : Set ℕ) {i j : ℕ} (h : i ≤ j) (ω ω' : Sample) :
    before s i (splice j ω ω') = before s i ω :=
  Finset.prod_congr rfl fun l hl ↦ by rw [splice_lt ((Finset.mem_range.1 hl).trans_le h)]

lemma ex_walk (z : ℝ) (i : ℕ) (ω : Sample) :
    ex (z * walk i ω) = ∏ l ∈ Finset.range i, ex (z * jump (ω l).2) := by
  induction i with
  | zero => simp
  | succ i ih => rw [walk_succ, mul_add, ex_add, ih, Finset.prod_range_succ]

/-- The moment of the `i`-th position of the walk on the event that the first `i` labels lie in
`s`. -/
lemma lintegral_before_walk (z : ℝ) (s : Set ℕ) (i : ℕ) :
    ∫⁻ ω, before s i ω * ex (z * walk i ω) ∂law = mom z s ^ i := by
  have h := lintegral_prod_first (f := fun _ k ↦ s.indicator (fun k ↦ ex (z * jump k)) k)
    ((measurable_of_countable (s.indicator fun k ↦ ex (z * jump k))).comp measurable_snd) i
  simp only [lintegral_const, measure_univ, mul_one] at h
  rw [mom, ← h]
  refine lintegral_congr fun ω ↦ ?_
  rw [before, ex_walk, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  by_cases hl : (ω l).2 ∈ s <;> simp [hl]

lemma lintegral_walk (z : ℝ) (i : ℕ) : ∫⁻ ω, ex (z * walk i ω) ∂law = mom z univ ^ i := by
  rw [← lintegral_before_walk]; simp [before_univ]

lemma tsum_rpow_le (a : ℕ → ℝ≥0∞) {z : ℝ} (h0 : 0 < z) (h1 : z ≤ 1) :
    (∑' i, a i) ^ z ≤ ∑' i, a i ^ z := by
  have hf : ∀ s : Finset ℕ, (∑ i ∈ s, a i) ^ z ≤ ∑' i, a i ^ z := fun s ↦ by
    refine le_trans ?_ (ENNReal.sum_le_tsum s)
    classical
    induction s using Finset.induction_on with
    | empty => simp [h0]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (ENNReal.rpow_add_le_add_rpow _ _ h0.le h1).trans (by gcongr)
  exact le_of_tendsto' ((ENNReal.continuous_rpow_const (y := z)).tendsto _ |>.comp
    ENNReal.summable.hasSum) hf

/-- The moment bound (3) of the written proof, in a form which also covers the early part. -/
theorem lintegral_early_rpow {z : ℝ} (h0 : 0 < z) (h1 : z ≤ 1) (s : Set ℕ) :
    ∫⁻ ω, early s ω ^ z ∂law ≤ 2 * (1 - mom z s)⁻¹ := by
  calc ∫⁻ ω, early s ω ^ z ∂law
      ≤ ∫⁻ ω, ∑' i, (before s i ω * ctrl i ω) ^ z ∂law :=
        lintegral_mono fun ω ↦ tsum_rpow_le _ h0 h1
    _ = ∑' i, ∫⁻ ω, (before s i ω * ctrl i ω) ^ z ∂law :=
        lintegral_tsum fun i ↦ by fun_prop
    _ ≤ ∑' i, 2 * mom z s ^ i := by
        refine ENNReal.tsum_le_tsum fun i ↦ ?_
        calc ∫⁻ ω, (before s i ω * ctrl i ω) ^ z ∂law
            ≤ ∫⁻ ω, before s i ω * ex (z * walk i ω) * (1 + ENNReal.ofReal (ω i).1) ∂law := by
              refine lintegral_mono fun ω ↦ ?_
              rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, ctrl, ENNReal.mul_rpow_of_nonneg _ _ h0.le,
                ex_rpow, ← mul_assoc]
              refine mul_le_mul' (mul_le_mul' ?_ le_rfl) ?_
              · by_cases h : ∀ l < i, (ω l).2 ∈ s
                · simp [before_eq_one h]
                · simp [before_eq_zero h, h0]
              · exact (ENNReal.rpow_le_rpow_of_exponent_le le_self_add h1).trans
                  (ENNReal.rpow_one _).le
          _ = 2 * mom z s ^ i := by
              rw [lintegral_splice i (by fun_prop), ← lintegral_before_walk,
                ← lintegral_one_add_wait, mul_comm, ← lintegral_mul_const _ (by fun_prop)]
              refine lintegral_congr fun ω ↦ ?_
              rw [← lintegral_const_mul _ (by fun_prop)]
              simp only [splice_self, before_splice s le_rfl, walk_splice_le le_rfl]
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]

lemma small_le : 4 * small ≤ 2⁻¹ := by
  rw [small, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num), show (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (2⁻¹) by
      rw [ENNReal.ofReal_inv_of_pos two_pos]; norm_num]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

lemma inv_one_sub_le {m : ℝ≥0∞} (h : m ≤ 2⁻¹) : (1 - m)⁻¹ ≤ 2 := by
  rw [ENNReal.inv_le_iff_inv_le]
  refine ENNReal.le_sub_of_add_le_right (ne_top_of_le_ne_top (by simp) h) ?_
  exact (by gcongr : 2⁻¹ + m ≤ 2⁻¹ + 2⁻¹).trans ENNReal.inv_two_add_inv_two.le

lemma lintegral_early_univ : ∫⁻ ω, early univ ω ^ (1 / 2 : ℝ) ∂law ≤ 4 := by
  refine (lintegral_early_rpow (by norm_num) (by norm_num) _).trans ?_
  have := inv_one_sub_le ((mom_half.trans (mul_le_mul' (by norm_num) le_rfl)).trans small_le)
  calc _ ≤ (2 : ℝ≥0∞) * 2 := by gcongr
    _ = 4 := by norm_num

lemma level_ge_two {k : ℕ} (hk : 1 ≤ k) : 2 ≤ level k := by
  have := level_mono hk; simpa [level] using this

lemma expo_mem {n : ℕ} (hn : 2 ≤ n) : 1 / 2 ≤ expo n ∧ expo n ≤ 1 := by
  have h2 := level_ge_two (show 1 ≤ n - 1 by omega)
  have h3 : (level (n - 1))⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) h2
  have h4 : 0 < (level (n - 1))⁻¹ := inv_pos.2 (level_pos _)
  unfold expo
  constructor <;> norm_num at * <;> linarith

lemma lintegral_early_expo {n : ℕ} (hn : 2 ≤ n) :
    ∫⁻ ω, early (Iio n) ω ^ expo n ∂law ≤ 4 := by
  refine (lintegral_early_rpow (by linarith [(expo_mem hn).1]) (expo_mem hn).2 _).trans ?_
  have := inv_one_sub_le (mom_expo (n := n) |>.trans small_le)
  calc _ ≤ (2 : ℝ≥0∞) * 2 := by gcongr
    _ = 4 := by norm_num

/-- The walk tends to `-∞`: `∑ e^(S_i / 2)` has finite expectation. -/
theorem ae_tendsto_walk : ∀ᵐ ω ∂law, Tendsto (fun j ↦ walk j ω) atTop atBot := by
  have h : ∫⁻ ω, ∑' i, ex (1 / 2 * walk i ω) ∂law ≠ ⊤ := by
    rw [lintegral_tsum fun i ↦ by fun_prop]
    simp_rw [lintegral_walk]
    rw [ENNReal.tsum_geometric]
    refine ne_top_of_le_ne_top (by simp)
      (inv_one_sub_le ((mom_half.trans (mul_le_mul' (by norm_num) le_rfl)).trans small_le))
  filter_upwards [ae_lt_top (Measurable.tsum fun i ↦ by fun_prop) h] with ω hω
  have ht := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne
  refine tendsto_atBot.2 fun c ↦ ?_
  filter_upwards [ht.eventually_lt_const (ex_pos (1 / 2 * c))] with i hi
  have := ex_lt.1 hi
  linarith

end

end RiveroTailOscillation
