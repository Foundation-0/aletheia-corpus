import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# The sample space of marks

A sample is a sequence of pairs `(w, k)`: a waiting time `w` and the label `k` of the jump which
ends it. The waiting times are exponential of rate one, the labels have the law `labelLaw`, and all
coordinates are independent. Label `0` is the jump `-drop` and label `k ≥ 1` is the jump
`level k = 2 ^ (k ^ 2)`.

The main tool is `measurePreserving_splice`: the first `j` pairs of one sample followed by a second
independent sample is again a sample.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace RiveroTailOscillation

noncomputable section

/-- Sequences of pairs (waiting time, label of the jump). -/
abbrev Sample : Type := ℕ → ℝ × ℕ

/-- `ex x` is `exp x` as an extended nonnegative real. -/
def ex (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

lemma ex_add (x y : ℝ) : ex (x + y) = ex x * ex y := by
  rw [ex, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]; rfl

@[simp] lemma ex_zero : ex 0 = 1 := by simp [ex]

lemma ex_ne_top (x : ℝ) : ex x ≠ ⊤ := ENNReal.ofReal_ne_top

lemma ex_pos (x : ℝ) : 0 < ex x := ENNReal.ofReal_pos.2 (Real.exp_pos _)

lemma ex_ne_zero (x : ℝ) : ex x ≠ 0 := (ex_pos x).ne'

lemma ex_le {x y : ℝ} : ex x ≤ ex y ↔ x ≤ y := by
  rw [ex, ex, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, Real.exp_le_exp]

lemma ex_lt {x y : ℝ} : ex x < ex y ↔ x < y := by
  rw [← not_le, ex_le, not_le]

lemma ex_mul_ex_neg (x : ℝ) : ex x * ex (-x) = 1 := by rw [← ex_add]; simp

lemma ex_rpow (x z : ℝ) : ex x ^ z = ex (z * x) := by
  rw [ex, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, mul_comm]; rfl

lemma ex_inv (x : ℝ) : (ex x)⁻¹ = ex (-x) := by
  rw [ex, ex, Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _)]

@[fun_prop] lemma continuous_ex : Continuous ex :=
  ENNReal.continuous_ofReal.comp Real.continuous_exp

@[fun_prop] lemma measurable_ex : Measurable ex := continuous_ex.measurable

/-- `e^(y) < e^s v` in the form used for the shifted tail. -/
lemma ex_lt_ex_mul {y s : ℝ} {v : ℝ≥0∞} : ex y < ex s * v ↔ ex (y - s) < v := by
  have h : ex y = ex s * ex (y - s) := by rw [← ex_add]; congr 1; ring
  rw [h, ENNReal.mul_lt_mul_iff_right (ex_ne_zero s) (ex_ne_top s)]

/-! ### The law of the labels -/

/-- The size of the negative jump. It is irrational, so the jumps do not lie in a lattice. -/
def drop : ℝ := 32 * √2

/-- The levels `2 ^ (k ^ 2)`. -/
def level (k : ℕ) : ℝ := 2 ^ (k ^ 2)

/-- The jump with label `k`. -/
def jump : ℕ → ℝ
  | 0 => -drop
  | k + 1 => level (k + 1)

lemma drop_ge : 40 ≤ drop := by
  have : (5 / 4 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  unfold drop; linarith

lemma level_pos (k : ℕ) : 0 < level k := by unfold level; positivity

lemma jump_of_pos {k : ℕ} (hk : 1 ≤ k) : jump k = level k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

lemma level_mono {k l : ℕ} (h : k ≤ l) : level k ≤ level l :=
  pow_le_pow_right₀ (by norm_num) (Nat.pow_le_pow_left h 2)

/-- The real weight `2^(-20) e^(-level k / 2) / level k` of the label `k ≥ 1`. -/
def wt (k : ℕ) : ℝ := (1 / 2) ^ 20 * (level k)⁻¹ * Real.exp (-(level k / 2))

lemma wt_pos (k : ℕ) : 0 < wt k := by have := level_pos k; unfold wt; positivity

/-- The weight of the label `k ≥ 1`. -/
def big (k : ℕ) : ℝ≥0∞ := ENNReal.ofReal (wt k)

lemma big_pos (k : ℕ) : 0 < big k := ENNReal.ofReal_pos.2 (wt_pos k)

lemma big_ne_top (k : ℕ) : big k ≠ ⊤ := ENNReal.ofReal_ne_top

/-- The probabilities of the labels. -/
def prob : ℕ → ℝ≥0∞
  | 0 => 1 - ∑' k, big (k + 1)
  | k + 1 => big (k + 1)

lemma prob_of_pos {k : ℕ} (hk : 1 ≤ k) : prob k = big k := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk; rfl

lemma level_inv_le (k : ℕ) : (level (k + 1))⁻¹ ≤ (1 / 2) ^ (k + 1) := by
  rw [level, ← inv_pow, ← one_div]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)

lemma tsum_half : ∑' k : ℕ, ENNReal.ofReal ((1 / 2) ^ (k + 1)) = 1 := by
  have h := (hasSum_geometric_two' 1)
  have h2 : HasSum (fun k : ℕ ↦ ((1 : ℝ) / 2) ^ (k + 1)) 1 := by
    convert h using 2 with k
    rw [pow_succ, one_div_pow]; ring
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) h2.summable, h2.tsum_eq,
    ENNReal.ofReal_one]

/-- `2^(-20)` as an extended nonnegative real. -/
def small : ℝ≥0∞ := ENNReal.ofReal ((1 / 2) ^ 20)

lemma tsum_small_level_inv :
    ∑' k, ENNReal.ofReal ((1 / 2) ^ 20 * (level (k + 1))⁻¹) ≤ small := by
  calc _ ≤ ∑' k : ℕ, small * ENNReal.ofReal ((1 / 2) ^ (k + 1)) := by
        refine ENNReal.tsum_le_tsum fun k ↦ ?_
        rw [small, ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (level_inv_le k) (by positivity))
    _ = small := by rw [ENNReal.tsum_mul_left, tsum_half, mul_one]

lemma tsum_big_le : ∑' k, big (k + 1) ≤ small := by
  refine le_trans (ENNReal.tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal ?_) tsum_small_level_inv
  have := level_pos (k + 1)
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by linarith))

lemma small_le_one : small ≤ 1 := by
  rw [small, ENNReal.ofReal_le_one]; norm_num

lemma tsum_prob : ∑' k, prob k = 1 := by
  rw [tsum_eq_zero_add' ENNReal.summable]
  exact tsub_add_cancel_of_le (tsum_big_le.trans small_le_one)

lemma prob_zero_le : prob 0 ≤ 1 := tsub_le_self

/-- The law of a label. -/
def labelLaw : Measure ℕ := Measure.count.withDensity prob

lemma lintegral_labelLaw (f : ℕ → ℝ≥0∞) : ∫⁻ k, f k ∂labelLaw = ∑' k, prob k * f k := by
  rw [labelLaw, lintegral_withDensity_eq_lintegral_mul _ (measurable_of_countable _)
    (measurable_of_countable _), lintegral_count]
  rfl

instance : IsProbabilityMeasure labelLaw := by
  constructor
  have := lintegral_labelLaw 1
  simpa [tsum_prob] using this

lemma labelLaw_singleton (k : ℕ) : labelLaw {k} = prob k := by
  rw [← lintegral_indicator_one (measurableSet_singleton k), lintegral_labelLaw,
    tsum_eq_single k (fun l hl ↦ by simp [hl])]
  simp

/-! ### Exponential moments of a jump -/

/-- `∫ exp (z J)` over the labels in `s`. -/
def mom (z : ℝ) (s : Set ℕ) : ℝ≥0∞ :=
  ∫⁻ k, s.indicator (fun k ↦ ex (z * jump k)) k ∂labelLaw

lemma mom_eq (z : ℝ) (s : Set ℕ) :
    mom z s = prob 0 * s.indicator (fun k ↦ ex (z * jump k)) 0 +
      ∑' k, big (k + 1) * s.indicator (fun k ↦ ex (z * jump k)) (k + 1) := by
  rw [mom, lintegral_labelLaw, tsum_eq_zero_add' ENNReal.summable]; rfl

lemma ex_drop_le {z : ℝ} (hz : 1 / 2 ≤ z) : ex (z * jump 0) ≤ small := by
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : z * jump 0 ≤ -((20 : ℕ) : ℝ) := by
    have := drop_ge
    simp only [jump]; push_cast; nlinarith
  refine (Real.exp_le_exp.2 h1).trans ?_
  rw [Real.exp_neg, ← Real.exp_one_pow, ← inv_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ _
  rw [one_div]
  exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)])

lemma big_mul_ex (k : ℕ) (z : ℝ) :
    big k * ex (z * level k) =
      ENNReal.ofReal ((1 / 2) ^ 20 * (level k)⁻¹) * ex ((z - 1 / 2) * level k) := by
  have := level_pos k
  rw [big, wt, ENNReal.ofReal_mul (by positivity), mul_assoc]
  congr 1
  rw [show ENNReal.ofReal (Real.exp (-(level k / 2))) = ex (-(level k / 2)) from rfl, ← ex_add]
  congr 1; ring

/-- The moment of order `1/2` of the exponential of a jump. -/
lemma mom_half : mom (1 / 2) univ ≤ 2 * small := by
  rw [mom_eq, two_mul]
  refine add_le_add ?_ ?_
  · rw [indicator_univ]
    exact (mul_le_mul' prob_zero_le (ex_drop_le le_rfl)).trans (one_mul _).le
  · refine le_trans (ENNReal.tsum_le_tsum fun k ↦ ?_) tsum_small_level_inv
    rw [indicator_univ, jump_of_pos (by omega), big_mul_ex]
    simp

/-- The exponent used below the level `n`. -/
def expo (n : ℕ) : ℝ := 1 / 2 + (level (n - 1))⁻¹

/-- The moment of order `expo n`, over the labels below `n`. -/
lemma mom_expo {n : ℕ} : mom (expo n) (Iio n) ≤ 4 * small := by
  have h0 := level_pos (n - 1)
  rw [mom_eq, show (4 : ℝ≥0∞) * small = small + small * 3 by ring]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul' prob_zero_le ((indicator_le_self (Iio n) (fun k ↦ ex (expo n * jump k))
      0).trans (ex_drop_le ?_))).trans (one_mul _).le
    unfold expo; linarith [inv_pos.2 h0]
  · calc _ ≤ ∑' k, ENNReal.ofReal ((1 / 2) ^ 20 * (level (k + 1))⁻¹) * 3 := by
          refine ENNReal.tsum_le_tsum fun k ↦ ?_
          by_cases hk : k + 1 ∈ Iio n
          · rw [indicator_of_mem hk, jump_of_pos (by omega), big_mul_ex]
            refine mul_le_mul' le_rfl ?_
            have h1 : (expo n - 1 / 2) * level (k + 1) ≤ 1 := by
              have := level_mono (show k + 1 ≤ n - 1 by simp at hk; omega)
              rw [expo, add_sub_cancel_left, inv_mul_le_iff₀ h0]; linarith
            calc ex _ ≤ ex 1 := ex_le.2 h1
              _ ≤ ENNReal.ofReal 3 :=
                ENNReal.ofReal_le_ofReal (Real.exp_one_lt_d9.le.trans (by norm_num))
              _ = 3 := by norm_num
          · rw [indicator_of_notMem hk]; simp
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_right]; exact mul_le_mul' tsum_small_level_inv le_rfl

/-! ### The product measure -/

instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

/-- The law of one pair (waiting time, label). -/
def markLaw : Measure (ℝ × ℕ) := (expMeasure 1).prod labelLaw

instance : IsProbabilityMeasure markLaw := by unfold markLaw; infer_instance

/-- The law of the sequence of pairs. -/
def law : Measure Sample := Measure.infinitePi fun _ ↦ markLaw

instance : IsProbabilityMeasure law := by unfold law; infer_instance

/-- The first `j` pairs of `ω` followed by `ω'`. -/
def splice (j : ℕ) (ω ω' : Sample) : Sample := fun i ↦ if i < j then ω i else ω' (i - j)

lemma splice_lt {j i : ℕ} (h : i < j) (ω ω' : Sample) : splice j ω ω' i = ω i := by
  simp [splice, h]

@[simp] lemma splice_add (j i : ℕ) (ω ω' : Sample) : splice j ω ω' (j + i) = ω' i := by
  simp [splice]

@[simp] lemma splice_self (j : ℕ) (ω ω' : Sample) : splice j ω ω' j = ω' 0 :=
  splice_add j 0 ω ω'

lemma measurable_splice (j : ℕ) : Measurable fun p : Sample × Sample ↦ splice j p.1 p.2 := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases h : i < j
  · simp only [splice, h, ite_true]; fun_prop
  · simp only [splice, h, ite_false]; fun_prop

theorem measurePreserving_splice (j : ℕ) :
    MeasurePreserving (fun p : Sample × Sample ↦ splice j p.1 p.2) (law.prod law) law := by
  refine ⟨measurable_splice j, Measure.eq_infinitePi _ fun s t ht ↦ ?_⟩
  rw [Measure.map_apply (measurable_splice j) (.pi s.countable_toSet fun i _ ↦ ht i)]
  set s1 := s.filter (· < j)
  set s2 := (s.filter fun i ↦ ¬ i < j).image (· - j)
  have he : (fun p : Sample × Sample ↦ splice j p.1 p.2) ⁻¹' (s : Set ℕ).pi t =
      ((s1 : Set ℕ).pi t) ×ˢ ((s2 : Set ℕ).pi fun i ↦ t (i + j)) := by
    ext ⟨ω, ω'⟩
    simp only [mem_preimage, Set.mem_pi, SetLike.mem_coe, mem_prod, s1, s2, Finset.mem_filter,
      Finset.mem_image, splice]
    constructor
    · refine fun h ↦ ⟨fun i hi ↦ by simpa [hi.2] using h i hi.1, ?_⟩
      rintro _ ⟨i, hi, rfl⟩
      have := h i hi.1
      rw [ite_eq_right hi.2] at this
      rwa [Nat.sub_add_cancel (not_lt.1 hi.2)]
    · rintro ⟨h1, h2⟩ i hi
      split_ifs with h
      · exact h1 i ⟨hi, h⟩
      · have := h2 _ ⟨i, ⟨hi, h⟩, rfl⟩
        rwa [Nat.sub_add_cancel (not_lt.1 h)] at this
  rw [he, Measure.prod_prod, law, Measure.infinitePi_pi _ (fun i _ ↦ ht i),
    Measure.infinitePi_pi _ (fun i _ ↦ ht _),
    ← Finset.prod_filter_mul_prod_filter_not s (· < j)]
  congr 1
  rw [Finset.prod_image]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Nat.sub_add_cancel (not_lt.1 (Finset.mem_filter.1 hi).2)]
  · intro a ha b hb hab
    simp only [Finset.coe_filter, mem_ofPred_eq] at ha hb
    simp only at hab
    omega

/-- Integrate over the first `j` pairs and over the rest separately. -/
theorem lintegral_splice (j : ℕ) {f : Sample → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f ω ∂law = ∫⁻ ω, ∫⁻ ω', f (splice j ω ω') ∂law ∂law := by
  rw [← (measurePreserving_splice j).lintegral_comp hf]
  exact lintegral_prod _ (hf.comp (measurable_splice j)).aemeasurable

/-- The law of the first pair. -/
theorem lintegral_first {f : ℝ → ℕ → ℝ≥0∞} (hf : Measurable fun p : ℝ × ℕ ↦ f p.1 p.2) :
    ∫⁻ ω, f (ω 0).1 (ω 0).2 ∂law = ∫⁻ k, ∫⁻ w, f w k ∂expMeasure 1 ∂labelLaw := by
  have h := (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ markLaw) 0).lintegral_comp hf
  refine h.trans ?_
  rw [markLaw, lintegral_prod_symm _ hf.aemeasurable]

lemma lintegral_label (f : ℕ → ℝ≥0∞) : ∫⁻ ω, f (ω 0).2 ∂law = ∫⁻ k, f k ∂labelLaw := by
  rw [lintegral_first (f := fun _ k ↦ f k) ((measurable_of_countable f).comp measurable_snd)]
  simp

lemma lintegral_wait {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω, f (ω 0).1 ∂law = ∫⁻ w, f w ∂expMeasure 1 := by
  rw [lintegral_first (f := fun w _ ↦ f w) (hf.comp measurable_fst)]
  simp

/-! ### The skeleton walk -/

/-- The sum of the first `j` jumps. -/
def walk (j : ℕ) (ω : Sample) : ℝ := ∑ i ∈ Finset.range j, jump (ω i).2

/-- The time of the `j`-th jump. -/
def time (j : ℕ) (ω : Sample) : ℝ := ∑ i ∈ Finset.range j, (ω i).1

@[simp] lemma walk_zero (ω : Sample) : walk 0 ω = 0 := by simp [walk]

@[simp] lemma time_zero (ω : Sample) : time 0 ω = 0 := by simp [time]

lemma walk_succ (j : ℕ) (ω : Sample) : walk (j + 1) ω = walk j ω + jump (ω j).2 :=
  Finset.sum_range_succ _ _

lemma time_succ (j : ℕ) (ω : Sample) : time (j + 1) ω = time j ω + (ω j).1 :=
  Finset.sum_range_succ _ _

lemma walk_splice_le {i j : ℕ} (h : i ≤ j) (ω ω' : Sample) :
    walk i (splice j ω ω') = walk i ω :=
  Finset.sum_congr rfl fun k hk ↦ by
    rw [splice_lt ((Finset.mem_range.1 hk).trans_le h)]

lemma time_splice_le {i j : ℕ} (h : i ≤ j) (ω ω' : Sample) :
    time i (splice j ω ω') = time i ω :=
  Finset.sum_congr rfl fun k hk ↦ by
    rw [splice_lt ((Finset.mem_range.1 hk).trans_le h)]

lemma walk_splice_add (j i : ℕ) (ω ω' : Sample) :
    walk (j + i) (splice j ω ω') = walk j ω + walk i ω' := by
  rw [walk, Finset.sum_range_add, ← walk, walk_splice_le le_rfl]
  simp [walk]

lemma time_splice_add (j i : ℕ) (ω ω' : Sample) :
    time (j + i) (splice j ω ω') = time j ω + time i ω' := by
  rw [time, Finset.sum_range_add, ← time, time_splice_le le_rfl]
  simp [time]

@[fun_prop] lemma measurable_jump : Measurable jump := measurable_of_countable _

@[fun_prop] lemma measurable_walk (j : ℕ) : Measurable (walk j) :=
  Finset.measurable_sum _ fun i _ ↦
    measurable_jump.comp (measurable_snd.comp (measurable_pi_apply i))

@[fun_prop] lemma measurable_time (j : ℕ) : Measurable (time j) :=
  Finset.measurable_sum _ fun i _ ↦ measurable_fst.comp (measurable_pi_apply i)

/-! ### Products over the first pairs -/

/-- A product of functions of the first `j` pairs times a function of the next waiting time. -/
theorem lintegral_prod_first {f : ℝ → ℕ → ℝ≥0∞} (hf : Measurable fun p : ℝ × ℕ ↦ f p.1 p.2)
    (j : ℕ) :
    ∫⁻ ω, ∏ i ∈ Finset.range j, f (ω i).1 (ω i).2 ∂law =
      (∫⁻ k, ∫⁻ w, f w k ∂expMeasure 1 ∂labelLaw) ^ j := by
  have hm : ∀ i, Measurable fun ω : Sample ↦ f (ω i).1 (ω i).2 := fun i ↦
    hf.comp (measurable_pi_apply i)
  induction j with
  | zero => simp
  | succ j ih =>
    rw [lintegral_splice j (Finset.measurable_fun_prod _ fun i _ ↦ hm i), pow_succ, ← ih,
      ← lintegral_first hf, ← lintegral_mul_const _ (Finset.measurable_fun_prod _ fun i _ ↦ hm i)]
    refine lintegral_congr fun ω ↦ ?_
    rw [← lintegral_const_mul _ (hm 0)]
    refine lintegral_congr fun ω' ↦ ?_
    rw [Finset.prod_range_succ, splice_self]
    congr 1
    exact Finset.prod_congr rfl fun i hi ↦ by rw [splice_lt (Finset.mem_range.1 hi)]

end

end RiveroTailOscillation
