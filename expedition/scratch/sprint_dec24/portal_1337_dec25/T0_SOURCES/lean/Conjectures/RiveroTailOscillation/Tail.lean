import Conjectures.RiveroTailOscillation.Moments
import Mathlib.MeasureTheory.Integral.Indicator

/-!
# The tail at the levels `2 ^ (n ^ 2) + t`

For a functional `V` of the skeleton which satisfies `IsPathFunctional`, the tail
`P(V > exp (level n + t))`, divided by the probability `big n` of the label `n`, converges to
`profile V t = ∑ⱼ P(e^(S_j) V' > e^t)`, with `V'` independent of `S_j`, as soon as the laws in
the series have no atom at `e^t`. This is formula (5) of the written proof.

The proof splits the sample at the first label `≥ n`.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace RiveroTailOscillation

noncomputable section

/-- The properties of the exponential of the supremum and of the exponential functional which are
used in the limit theorem. -/
structure IsPathFunctional (V : Sample → ℝ≥0∞) : Prop where
  measurable : Measurable V
  le_early : ∀ ω, V ω ≤ early univ ω
  lower : ∀ j ω ω', ex (walk j ω) * V ω' ≤ V (splice j ω ω')
  upper : ∀ j ω ω', V (splice j ω ω') ≤ ∑ i ∈ Finset.range j, ctrl i ω + ex (walk j ω) * V ω'

/-- The tail `P(V > e^u)`. -/
def tail (V : Sample → ℝ≥0∞) (u : ℝ) : ℝ≥0∞ := law {ω | ex u < V ω}

/-- The limit profile (4). -/
def profile (V : Sample → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ := ∑' j, ∫⁻ ω, tail V (t - walk j ω) ∂law

variable {V : Sample → ℝ≥0∞}

lemma tail_antitone (V : Sample → ℝ≥0∞) : Antitone (tail V) := fun _ _ h ↦
  measure_mono fun _ hω ↦ (ex_le.2 h).trans_lt hω

@[fun_prop] lemma measurable_tail (V : Sample → ℝ≥0∞) : Measurable (tail V) :=
  (tail_antitone V).measurable

lemma markov_rpow {W : Sample → ℝ≥0∞} (hW : Measurable W) {z : ℝ} (hz : 0 < z) {y : ℝ≥0∞}
    (hy : y ≠ 0) (hy' : y ≠ ⊤) : law {ω | y < W ω} ≤ (y ^ z)⁻¹ * ∫⁻ ω, W ω ^ z ∂law := by
  have h := meas_ge_le_lintegral_div (μ := law) (hW.pow_const z).aemeasurable
    (ε := y ^ z) (by simp [hy, hy']) (by simp [hy, hy'])
  rw [ENNReal.div_eq_inv_mul] at h
  refine le_trans (measure_mono fun ω hω ↦ ?_) h
  exact ENNReal.rpow_le_rpow (le_of_lt hω) hz.le

lemma IsPathFunctional.tail_le (hV : IsPathFunctional V) (u : ℝ) :
    tail V u ≤ 4 * ex (-(u / 2)) := by
  refine (markov_rpow hV.measurable (z := 1 / 2) (by norm_num) (ex_ne_zero u)
    (ex_ne_top u)).trans ?_
  rw [ex_rpow, ex_inv, mul_comm]
  refine mul_le_mul' ((lintegral_mono fun ω ↦ ?_).trans lintegral_early_univ)
    (ex_le.2 (by linarith))
  exact ENNReal.rpow_le_rpow (hV.le_early ω) (by norm_num)

lemma IsPathFunctional.tail_shift_le (hV : IsPathFunctional V) (t s : ℝ) :
    tail V (t - s) ≤ 4 * ex (-(t / 2)) * ex (1 / 2 * s) := by
  refine (hV.tail_le _).trans (le_of_eq ?_)
  rw [mul_assoc, ← ex_add]; congr 2; ring

lemma mom_le : mom (1 / 2) univ ≤ 2⁻¹ :=
  (mom_half.trans (mul_le_mul' (by norm_num) le_rfl)).trans small_le

lemma lintegral_tail_shift_le (hV : IsPathFunctional V) (t : ℝ) (j : ℕ) :
    ∫⁻ ω, tail V (t - walk j ω) ∂law ≤ 4 * ex (-(t / 2)) * mom (1 / 2) univ ^ j := by
  rw [← lintegral_walk, ← lintegral_const_mul _ (by fun_prop)]
  exact lintegral_mono fun ω ↦ hV.tail_shift_le _ _

lemma tsum_bound_ne_top (t : ℝ) : ∑' j, 4 * ex (-(t / 2)) * mom (1 / 2) univ ^ j ≠ ⊤ := by
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (ex_ne_top _))
    (ne_top_of_le_ne_top (by simp) (inv_one_sub_le mom_le))

lemma IsPathFunctional.profile_ne_top (hV : IsPathFunctional V) (t : ℝ) : profile V t ≠ ⊤ :=
  ne_top_of_le_ne_top (tsum_bound_ne_top t)
    (ENNReal.tsum_le_tsum fun j ↦ lintegral_tail_shift_le hV t j)

/-- The tail is continuous at points which are not atoms. -/
lemma tendsto_tail (hV : IsPathFunctional V) {u : ℕ → ℝ} {x : ℝ} (hu : Tendsto u atTop (𝓝 x))
    (hx : law {ω | V ω = ex x} = 0) : Tendsto (fun m ↦ tail V (u m)) atTop (𝓝 (tail V x)) := by
  have hm := hV.measurable
  have hc : Tendsto (fun m ↦ ex (u m)) atTop (𝓝 (ex x)) := (continuous_ex.tendsto x).comp hu
  refine tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure _
    (measurableSet_lt measurable_const hm) (fun m ↦ measurableSet_lt measurable_const hm) ?_
  have hne : ∀ᵐ ω ∂law, V ω ≠ ex x := by rw [ae_iff]; simpa using hx
  filter_upwards [hne] with ω hω
  rcases lt_or_gt_of_ne hω with h | h
  · filter_upwards [hc.eventually_const_lt h] with m hm
    exact iff_of_false hm.le.not_gt h.le.not_gt
  · filter_upwards [hc.eventually_lt_const h] with m hm
    exact iff_of_true hm h

/-- The profile is continuous at points where the laws of its series have no atoms. -/
lemma tendsto_profile (hV : IsPathFunctional V) {t : ℝ}
    (ht : ∀ j, ∀ᵐ ω ∂law, law {ω' | V ω' = ex (t - walk j ω)} = 0) :
    Tendsto (fun m : ℕ ↦ profile V (t - 1 / ((m : ℝ) + 1))) atTop (𝓝 (profile V t)) := by
  have hu : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hbd : ∀ (m : ℕ) (s : ℝ), tail V (t - 1 / ((m : ℝ) + 1) - s) ≤ tail V (t - 1 - s) := by
    intro m s
    refine tail_antitone V ?_
    have : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    linarith
  unfold profile
  simp_rw [← lintegral_count]
  refine tendsto_lintegral_of_dominated_convergence
    (fun j ↦ ∫⁻ ω, tail V (t - 1 - walk j ω) ∂law) (fun _ ↦ measurable_of_countable _)
    (fun m ↦ ae_of_all _ fun j ↦ lintegral_mono fun ω ↦ hbd m _) ?_ (ae_of_all _ fun j ↦ ?_)
  · rw [lintegral_count]; exact hV.profile_ne_top (t - 1)
  · refine tendsto_lintegral_of_dominated_convergence
      (fun ω ↦ tail V (t - 1 - walk j ω)) (fun _ ↦ by fun_prop)
      (fun m ↦ ae_of_all _ fun ω ↦ hbd m _) ?_ ?_
    · exact ne_top_of_le_ne_top (hV.profile_ne_top (t - 1))
        (ENNReal.le_tsum (f := fun j ↦ ∫⁻ ω, tail V (t - 1 - walk j ω) ∂law) j)
    · filter_upwards [ht j] with ω hω
      refine tendsto_tail hV ?_ hω
      simpa using (hu.const_sub t).sub_const (walk j ω)

/-! ### Splitting at the first label at least `n` -/

/-- The first label `≥ n` has index `j`. -/
def firstAt (n j : ℕ) : Set Sample := {ω | (∀ i < j, (ω i).2 ∈ Iio n) ∧ (ω j).2 ∈ Ici n}

lemma firstAt_indicator (n j : ℕ) (ω : Sample) :
    (firstAt n j).indicator 1 ω = before (Iio n) j ω * (Ici n).indicator 1 (ω j).2 := by
  by_cases h : ∀ i < j, (ω i).2 ∈ Iio n
  · by_cases h2 : (ω j).2 ∈ Ici n
    · rw [indicator_of_mem (show ω ∈ firstAt n j from ⟨h, h2⟩), before_eq_one h,
        indicator_of_mem h2]
      simp
    · rw [indicator_of_notMem (fun h' ↦ h2 h'.2), indicator_of_notMem h2, mul_zero]
  · rw [indicator_of_notMem (fun h' ↦ h h'.1), before_eq_zero h, zero_mul]

lemma measurableSet_firstAt (n j : ℕ) : MeasurableSet (firstAt n j) := by
  have h : ∀ (i : ℕ) (s : Set ℕ), MeasurableSet {ω : Sample | (ω i).2 ∈ s} := fun i s ↦
    (measurable_snd.comp (measurable_pi_apply i)) (.of_discrete (s := s))
  have he : firstAt n j = (⋂ i ∈ Finset.range j, {ω : Sample | (ω i).2 ∈ Iio n}) ∩
      {ω | (ω j).2 ∈ Ici n} := by
    ext ω; simp [firstAt]
  rw [he]
  exact (Finset.measurableSet_biInter _ fun i _ ↦ h i _).inter (h j _)

lemma pairwise_disjoint_firstAt (n : ℕ) : Pairwise fun i j ↦ Disjoint (firstAt n i) (firstAt n j) := by
  have key : ∀ i j, i < j → Disjoint (firstAt n i) (firstAt n j) := fun i j hij ↦
    Set.disjoint_left.2 fun ω h1 h2 ↦ by
      have := h1.2; have := h2.1 i hij; simp at *; omega
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

lemma firstAt_splice {n j : ℕ} {ω ω' : Sample} :
    splice (j + 1) ω ω' ∈ firstAt n j ↔ ω ∈ firstAt n j := by
  simp only [firstAt, mem_ofPred_eq, splice_lt (Nat.lt_succ_self j)]
  refine and_congr_left fun _ ↦ forall₂_congr fun i hi ↦ ?_
  rw [splice_lt (hi.trans (Nat.lt_succ_self j))]

/-- Almost surely some label is at least `n`. -/
lemma ae_exists_firstAt {n : ℕ} (hn : 1 ≤ n) : ∀ᵐ ω ∂law, ∃ j, ω ∈ firstAt n j := by
  have hlt : labelLaw (Iio n) < 1 := by
    have h1 : labelLaw (Iio n) + labelLaw {n} ≤ 1 := by
      rw [← measure_union (by simp) (measurableSet_singleton n)]; exact prob_le_one
    rw [labelLaw_singleton, prob_of_pos hn] at h1
    exact (ENNReal.lt_add_right (measure_ne_top _ _) (big_pos n).ne').trans_le h1
  have hle : ∀ j, law {ω | ¬ ∃ j, ω ∈ firstAt n j} ≤ labelLaw (Iio n) ^ j := fun j ↦ by
    have hm := lintegral_before_walk 0 (Iio n) j
    simp only [zero_mul, ex_zero, mul_one, mom] at hm
    rw [show (fun _ : ℕ ↦ (1 : ℝ≥0∞)) = 1 from rfl,
      lintegral_indicator_one (measurableSet_Iio (a := n))] at hm
    rw [← hm]
    refine meas_le_lintegral₀ (by fun_prop) fun ω hω ↦ (before_eq_one ?_).ge
    intro l _
    simp only [mem_ofPred_eq, not_exists] at hω
    induction l using Nat.strong_induction_on with
    | _ l ih =>
      by_contra h
      exact hω l ⟨fun i hi ↦ ih i hi (by omega), by simpa using h⟩
  rw [ae_iff]
  exact le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hlt) hle)
    zero_le

/-- The contribution of the first label `≥ n` at the index `j`, with a fresh functional after it. -/
def late (V : Sample → ℝ≥0∞) (n j : ℕ) (y : ℝ) : ℝ≥0∞ :=
  ∫⁻ ω, (firstAt n j).indicator 1 ω * tail V (y - walk (j + 1) ω) ∂law

lemma lintegral_firstAt_splice {n j : ℕ} {A : Set Sample} (hA : MeasurableSet A) :
    law (firstAt n j ∩ A) =
      ∫⁻ ω, (firstAt n j).indicator 1 ω * law {ω' | splice (j + 1) ω ω' ∈ A} ∂law := by
  have hf := measurableSet_firstAt n j
  rw [← lintegral_indicator_one (hf.inter hA),
    lintegral_splice (j + 1) (measurable_one.indicator (hf.inter hA))]
  refine lintegral_congr fun ω ↦ ?_
  have hs : Measurable (splice (j + 1) ω) := (measurable_splice (j + 1)).comp measurable_prodMk_left
  rw [show {ω' | splice (j + 1) ω ω' ∈ A} = splice (j + 1) ω ⁻¹' A from rfl,
    ← lintegral_indicator_one (hs hA), ← lintegral_const_mul _ (measurable_one.indicator (hs hA))]
  refine lintegral_congr fun ω' ↦ ?_
  by_cases h1 : ω ∈ firstAt n j
  · by_cases h2 : ω' ∈ splice (j + 1) ω ⁻¹' A
    · have h3 : splice (j + 1) ω ω' ∈ firstAt n j ∩ A := ⟨firstAt_splice.2 h1, h2⟩
      rw [indicator_of_mem h3, indicator_of_mem h1, indicator_of_mem h2]
      simp
    · rw [indicator_of_notMem (fun h ↦ h2 h.2), indicator_of_notMem h2, mul_zero]
  · rw [indicator_of_notMem (fun h ↦ h1 (firstAt_splice.1 h.1)), indicator_of_notMem h1, zero_mul]

lemma tsum_late_le (hV : IsPathFunctional V) (n : ℕ) (y : ℝ) :
    ∑' j, late V n j y ≤ tail V y := by
  have hA : MeasurableSet {ω | ex y < V ω} := measurableSet_lt measurable_const hV.measurable
  calc _ ≤ ∑' j, law (firstAt n j ∩ {ω | ex y < V ω}) := by
        refine ENNReal.tsum_le_tsum fun j ↦ ?_
        rw [lintegral_firstAt_splice hA]
        refine lintegral_mono fun ω ↦ mul_le_mul' le_rfl (measure_mono fun ω' hω' ↦ ?_)
        exact (ex_lt_ex_mul.2 hω').trans_le (hV.lower _ _ _)
    _ = law (⋃ j, firstAt n j ∩ {ω | ex y < V ω}) := by
        refine (measure_iUnion (fun i j hij ↦ ?_)
          fun j ↦ (measurableSet_firstAt n j).inter hA).symm
        exact (pairwise_disjoint_firstAt n hij).mono inter_subset_left inter_subset_left
    _ ≤ _ := measure_mono (iUnion_subset fun j ↦ inter_subset_right)

lemma sum_ctrl_le_early {n j : ℕ} {ω ω' : Sample} (h : ω ∈ firstAt n j) :
    ∑ i ∈ Finset.range (j + 1), ctrl i ω ≤ early (Iio n) (splice (j + 1) ω ω') := by
  refine le_trans (Finset.sum_le_sum fun i hi ↦ ?_) (ENNReal.sum_le_tsum (Finset.range (j + 1)))
  have hi' : i < j + 1 := Finset.mem_range.1 hi
  rw [before_splice _ hi'.le, before_eq_one (fun l hl ↦ h.1 l (by omega)), one_mul, ctrl, ctrl,
    walk_splice_le hi'.le, splice_lt hi']

lemma tail_le_add_tsum_late (hV : IsPathFunctional V) {n : ℕ} (hn : 1 ≤ n) (y : ℝ) {η : ℝ}
    (hη : 0 < η) :
    tail V y ≤ law {ω | ENNReal.ofReal (1 - Real.exp (-η)) * ex y < early (Iio n) ω} +
      ∑' j, late V n j (y - η) := by
  set E := {ω | ENNReal.ofReal (1 - Real.exp (-η)) * ex y < early (Iio n) ω}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (measurable_early _)
  have hB : MeasurableSet {ω | ex y < V ω} := measurableSet_lt measurable_const hV.measurable
  have hA := hB.diff hE
  have hsplit : ex y = ENNReal.ofReal (1 - Real.exp (-η)) * ex y + ex (y - η) := by
    rw [show y - η = -η + y by ring, ex_add, ← add_mul, ex, ex,
      ← ENNReal.ofReal_add (by simp [hη.le]) (Real.exp_pos _).le]
    simp
  calc tail V y ≤ law (E ∪ ⋃ j, firstAt n j ∩ ({ω | ex y < V ω} \ E)) := by
        refine measure_mono_ae ?_
        filter_upwards [ae_exists_firstAt hn] with ω ⟨j, hj⟩ hω
        by_cases h : ω ∈ E
        · exact Or.inl h
        · exact Or.inr (mem_iUnion.2 ⟨j, hj, hω, h⟩)
    _ ≤ law E + ∑' j, law (firstAt n j ∩ ({ω | ex y < V ω} \ E)) :=
        (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_le _))
    _ ≤ _ := by
        refine add_le_add le_rfl (ENNReal.tsum_le_tsum fun j ↦ ?_)
        rw [lintegral_firstAt_splice hA]
        refine lintegral_mono fun ω ↦ ?_
        by_cases h : ω ∈ firstAt n j
        · refine mul_le_mul' le_rfl (measure_mono fun ω' hω' ↦ ?_)
          rw [mem_ofPred_eq, ← ex_lt_ex_mul]
          by_contra hc
          have h1 : early (Iio n) (splice (j + 1) ω ω') ≤ _ := not_lt.1 hω'.2
          have h2 := (hV.upper (j + 1) ω ω').trans
            (add_le_add ((sum_ctrl_le_early h).trans h1) (not_lt.1 hc))
          rw [← hsplit] at h2
          exact absurd hω'.1 h2.not_gt
        · rw [indicator_of_notMem h, zero_mul, zero_mul]

/-- The sum over the label which exceeds the cutoff. -/
lemma late_eq (V : Sample → ℝ≥0∞) (n j : ℕ) (y : ℝ) :
    late V n j y = ∫⁻ ω, before (Iio n) j ω *
      ∑' k, prob k * ((Ici n).indicator 1 k * tail V (y - walk j ω - jump k)) ∂law := by
  have hm : Measurable fun ω ↦ (firstAt n j).indicator 1 ω * tail V (y - walk (j + 1) ω) :=
    (measurable_one.indicator (measurableSet_firstAt n j)).mul (by fun_prop)
  rw [late, lintegral_splice j hm]
  refine lintegral_congr fun ω ↦ ?_
  rw [← lintegral_labelLaw, ← lintegral_label, ← lintegral_const_mul]
  · refine lintegral_congr fun ω' ↦ ?_
    rw [firstAt_indicator, before_splice _ le_rfl, splice_self, walk_succ, walk_splice_le le_rfl,
      splice_self, mul_assoc, sub_sub]
  · exact (measurable_of_countable (fun k ↦ (Ici n).indicator 1 k *
      tail V (y - walk j ω - jump k))).comp (measurable_snd.comp (measurable_pi_apply 0))

/-- The relative weight of the labels above `n`. -/
def rest (n : ℕ) : ℝ≥0∞ := ∑' i, ENNReal.ofReal (level n * (level (i + (n + 1)))⁻¹)

lemma rest_le (n : ℕ) : rest n ≤ ENNReal.ofReal ((1 / 2) ^ n) := by
  calc rest n ≤ ∑' i : ℕ, ENNReal.ofReal ((1 / 2) ^ n) * ENNReal.ofReal ((1 / 2) ^ (i + 1)) := by
        refine ENNReal.tsum_le_tsum fun i ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← pow_add]
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : level (i + (n + 1)) = level n * 2 ^ (2 * n * (i + 1) + (i + 1) ^ 2) := by
          rw [level, level, ← pow_add]; congr 1; ring
        have h0 := (level_pos n).ne'
        rw [h1, mul_inv, mul_inv_cancel_left₀ h0, ← inv_pow, ← one_div]
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
    _ = _ := by rw [ENNReal.tsum_mul_left, tsum_half, mul_one]

lemma big_mul_shift (n k : ℕ) (t : ℝ) :
    big k * ex (-((level n + t - level k) / 2)) =
      big n * (ex (-(t / 2)) * ENNReal.ofReal (level n * (level k)⁻¹)) := by
  have h0 := level_pos n
  have h1 := level_pos k
  rw [big, big, ex, ex, ← ENNReal.ofReal_mul (wt_pos k).le,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (wt_pos n).le]
  congr 1
  rw [wt, wt,
    show -((level n + t - level k) / 2) = level k / 2 + (-(level n / 2) + -(t / 2)) by ring,
    Real.exp_add, Real.exp_add, Real.exp_neg (level k / 2)]
  have := (Real.exp_pos (level k / 2)).ne'
  field_simp

lemma sum_labels_le (hV : IsPathFunctional V) {n : ℕ} (hn : 1 ≤ n) (t s : ℝ) :
    ∑' k, prob k * ((Ici n).indicator 1 k * tail V (level n + t - s - jump k)) ≤
      big n * (tail V (t - s) + 4 * ex (-(t / 2)) * ex (1 / 2 * s) * rest n) := by
  rw [← Summable.sum_add_tsum_nat_add' (k := n + 1) ENNReal.summable, mul_add]
  refine add_le_add ?_ ?_
  · rw [Finset.sum_range_succ, Finset.sum_eq_zero, zero_add]
    · rw [prob_of_pos hn, indicator_of_mem (by simp), jump_of_pos hn, Pi.one_apply, one_mul]
      refine mul_le_mul' le_rfl (le_of_eq ?_)
      congr 1; ring
    · intro k hk
      rw [indicator_of_notMem (by simpa using hk)]; simp
  · rw [rest, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun i ↦ ?_
    set k := i + (n + 1)
    rw [prob_of_pos (by omega), jump_of_pos (by omega)]
    calc _ ≤ big k * (1 * (4 * ex (-((level n + t - level k) / 2)) * ex (1 / 2 * s))) := by
          refine mul_le_mul' le_rfl (mul_le_mul' (indicator_le_self _ _ _) ?_)
          refine le_trans (le_of_eq ?_) (hV.tail_shift_le (level n + t - level k) s)
          congr 1; ring
      _ = 4 * ex (1 / 2 * s) * (big k * ex (-((level n + t - level k) / 2))) := by ring
      _ = _ := by rw [big_mul_shift]; ring

lemma le_sum_labels {n : ℕ} (hn : 1 ≤ n) (t s : ℝ) :
    big n * tail V (t - s) ≤
      ∑' k, prob k * ((Ici n).indicator 1 k * tail V (level n + t - s - jump k)) := by
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum n)
  rw [prob_of_pos hn, indicator_of_mem (by simp), jump_of_pos hn, Pi.one_apply, one_mul]
  congr 2; ring

lemma tsum_late_upper (hV : IsPathFunctional V) {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ∑' j, late V n j (level n + t) ≤
      big n * (profile V t + 8 * ex (-(t / 2)) * rest n) := by
  calc _ ≤ ∑' j, big n * (∫⁻ ω, tail V (t - walk j ω) ∂law +
        4 * ex (-(t / 2)) * rest n * mom (1 / 2) univ ^ j) := by
        refine ENNReal.tsum_le_tsum fun j ↦ ?_
        rw [late_eq, ← lintegral_walk, ← lintegral_const_mul _ (by fun_prop),
          ← lintegral_add_left (by fun_prop), ← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_mono fun ω ↦ ?_
        refine (mul_le_mul' (before_le_one _ _ _) (sum_labels_le hV hn _ _)).trans (le_of_eq ?_)
        ring
    _ ≤ _ := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        refine mul_le_mul' le_rfl (add_le_add le_rfl ?_)
        calc _ ≤ 4 * ex (-(t / 2)) * rest n * 2 := mul_le_mul' le_rfl (inv_one_sub_le mom_le)
          _ = _ := by ring

/-- The profile restricted to paths with labels below `n`. -/
def cutProfile (V : Sample → ℝ≥0∞) (n : ℕ) (t : ℝ) : ℝ≥0∞ :=
  ∑' j, ∫⁻ ω, before (Iio n) j ω * tail V (t - walk j ω) ∂law

lemma tsum_late_lower {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    big n * cutProfile V n t ≤ ∑' j, late V n j (level n + t) := by
  rw [cutProfile, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun j ↦ ?_
  rw [late_eq, ← lintegral_const_mul _ (by fun_prop)]
  refine lintegral_mono fun ω ↦ ?_
  calc _ = before (Iio n) j ω * (big n * tail V (t - walk j ω)) := by ring
    _ ≤ _ := mul_le_mul' le_rfl (le_sum_labels hn _ _)

lemma tendsto_cutProfile (V : Sample → ℝ≥0∞) (t : ℝ) :
    Tendsto (fun n ↦ cutProfile V n t) atTop (𝓝 (profile V t)) := by
  have hmono : ∀ j ω, Monotone fun n ↦ before (Iio n) j ω := fun j ω n n' h ↦
    Finset.prod_le_prod fun l _ ↦
      indicator_le_indicator_of_subset (Iio_subset_Iio h) (fun _ ↦ zero_le) _
  unfold cutProfile profile
  simp_rw [← lintegral_count]
  refine lintegral_tendsto_of_tendsto_of_monotone (fun _ ↦ (measurable_of_countable _).aemeasurable)
    (ae_of_all _ fun j n n' h ↦ lintegral_mono fun ω ↦ mul_le_mul' (hmono j ω h) le_rfl)
    (ae_of_all _ fun j ↦ ?_)
  refine lintegral_tendsto_of_tendsto_of_monotone (fun _ ↦ by fun_prop)
    (ae_of_all _ fun ω n n' h ↦ mul_le_mul' (hmono j ω h) le_rfl) (ae_of_all _ fun ω ↦ ?_)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_gt_atTop (∑ i ∈ Finset.range j, (ω i).2)] with n hn
  rw [before_eq_one, one_mul]
  exact fun l hl ↦ (Finset.single_le_sum (f := fun i ↦ (ω i).2) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.2 hl)).trans_lt hn

/-! ### The early part is negligible -/

lemma pow_aux (n : ℕ) : (n + 1) ^ 2 + (n + 1) ≤ 2 ^ (2 * n + 1) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h : 2 ^ (2 * (n + 1) + 1) = 4 * 2 ^ (2 * n + 1) := by ring
    rw [h]; nlinarith

lemma level_mul_exp_le {n : ℕ} (hn : 1 ≤ n) :
    level n * Real.exp (-(level n * (level (n - 1))⁻¹)) ≤ Real.exp (-n) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h1 : level (n + 1) * (level (n + 1 - 1))⁻¹ = 2 ^ (2 * n + 1) := by
    rw [Nat.add_sub_cancel, level, level, show (n + 1) ^ 2 = 2 * n + 1 + n ^ 2 by ring, pow_add,
      mul_inv_cancel_right₀ (by positivity)]
  have h2 : level (n + 1) ≤ Real.exp (((n + 1) ^ 2 : ℕ)) := by
    rw [level, ← Real.exp_one_pow]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) _
  have h3 : (((n + 1) ^ 2 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ) ≤ 2 ^ (2 * n + 1) := by
    exact_mod_cast pow_aux n
  rw [h1]
  calc _ ≤ Real.exp (((n + 1) ^ 2 : ℕ)) * Real.exp (-2 ^ (2 * n + 1)) := by gcongr
    _ = Real.exp ((((n + 1) ^ 2 : ℕ) : ℝ) + -2 ^ (2 * n + 1)) := (Real.exp_add _ _).symm
    _ ≤ _ := Real.exp_le_exp.2 (by linarith)

/-- The early part exceeds a fixed multiple of `e^(level n + t)` with probability `o (big n)`. -/
lemma early_negligible {n : ℕ} (hn : 2 ≤ n) (t : ℝ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) :
    law {ω | ENNReal.ofReal δ * ex (level n + t) < early (Iio n) ω} ≤
      big n * (ENNReal.ofReal (4 * 2 ^ 20 * δ⁻¹ * Real.exp |t|) * ex (-n)) := by
  obtain ⟨hz1, hz2⟩ := expo_mem hn
  set z := expo n
  have hz0 : 0 < z := by linarith
  have hb := level_pos n
  have hδ : δ = Real.exp (Real.log δ) := (Real.exp_log h0).symm
  have hlog : Real.log δ ≤ 0 := Real.log_nonpos h0.le h1
  have hy : ENNReal.ofReal δ * ex (level n + t) = ex (Real.log δ + (level n + t)) := by
    rw [ex_add (Real.log δ), show ex (Real.log δ) = ENNReal.ofReal δ by rw [ex, ← hδ]]
  rw [hy]
  refine (markov_rpow (measurable_early _) hz0 (ex_ne_zero _) (ex_ne_top _)).trans ?_
  refine (mul_le_mul' le_rfl (lintegral_early_expo hn)).trans ?_
  rw [ex_rpow, ex_inv, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, big, ex, ex,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (wt_pos n).le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hzl : z * level n = level n / 2 + level n * (level (n - 1))⁻¹ := by
    simp only [z, expo]; ring
  have e1 : Real.exp (-(z * (Real.log δ + (level n + t)))) ≤
      δ⁻¹ * Real.exp |t| * (Real.exp (-(level n / 2)) *
        Real.exp (-(level n * (level (n - 1))⁻¹))) := by
    rw [← Real.exp_add, show δ⁻¹ = Real.exp (-Real.log δ) by rw [Real.exp_neg, ← hδ],
      ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
    have h2 : -(z * t) ≤ |t| := by
      have := neg_abs_le t; have := abs_nonneg t; nlinarith
    have h3 : -(z * Real.log δ) ≤ -Real.log δ := by nlinarith
    nlinarith
  have e2 : Real.exp (-(level n * (level (n - 1))⁻¹)) ≤ (level n)⁻¹ * Real.exp (-n) := by
    rw [le_inv_mul_iff₀ hb]; exact level_mul_exp_le (by omega)
  calc _ ≤ δ⁻¹ * Real.exp |t| * (Real.exp (-(level n / 2)) *
        ((level n)⁻¹ * Real.exp (-n))) * 4 := by
        refine mul_le_mul_of_nonneg_right (e1.trans ?_) (by norm_num)
        gcongr
    _ = _ := by rw [wt]; ring

/-- Formula (5) of the written proof. -/
theorem tendsto_tail_div (hV : IsPathFunctional V) {t : ℝ}
    (ht : ∀ j, ∀ᵐ ω ∂law, law {ω' | V ω' = ex (t - walk j ω)} = 0) :
    Tendsto (fun n ↦ tail V (level n + t) / big n) atTop (𝓝 (profile V t)) := by
  refine tendsto_order.2 ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
  · filter_upwards [(tendsto_cutProfile V t).eventually_const_lt hc, eventually_ge_atTop 1]
      with n h1 hn
    refine h1.trans_le ?_
    rw [ENNReal.le_div_iff_mul_le (Or.inl (big_pos n).ne') (Or.inl (big_ne_top n)), mul_comm]
    exact (tsum_late_lower hn t).trans (tsum_late_le hV n _)
  · obtain ⟨m, hm⟩ := ((tendsto_profile hV ht).eventually_lt_const hc).exists
    set η : ℝ := 1 / ((m : ℝ) + 1)
    have hη : 0 < η := by positivity
    set δ : ℝ := 1 - Real.exp (-η)
    have hδ0 : 0 < δ := by
      have : Real.exp (-η) < 1 := by rw [Real.exp_lt_one_iff]; linarith
      simp only [δ]; linarith
    have hδ1 : δ ≤ 1 := by simp only [δ]; linarith [Real.exp_pos (-η)]
    set C1 := ENNReal.ofReal (4 * 2 ^ 20 * δ⁻¹ * Real.exp |t|)
    set C2 := 8 * ex (-((t - η) / 2))
    have hC2 : C2 ≠ ⊤ := ENNReal.mul_ne_top (by simp) (ex_ne_top _)
    have l1 : Tendsto (fun n : ℕ ↦ ex (-n)) atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ ↦ Real.exp (-n)) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
      have h := (ENNReal.continuous_ofReal.tendsto 0).comp this
      rw [ENNReal.ofReal_zero] at h
      exact h
    have l2 : Tendsto rest atTop (𝓝 0) := by
      have : Tendsto (fun n : ℕ ↦ ((1 : ℝ) / 2) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h := (ENNReal.continuous_ofReal.tendsto 0).comp this
      rw [ENNReal.ofReal_zero] at h
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le) rest_le
    have hlim : Tendsto (fun n : ℕ ↦ C1 * ex (-n) + (profile V (t - η) + C2 * rest n)) atTop
        (𝓝 (profile V (t - η))) := by
      have h1 := ENNReal.Tendsto.const_mul (a := C1) l1 (Or.inr ENNReal.ofReal_ne_top)
      have h2 := ENNReal.Tendsto.const_mul (a := C2) l2 (Or.inr hC2)
      simpa using h1.add (tendsto_const_nhds.add h2)
    filter_upwards [hlim.eventually_lt_const hm, eventually_ge_atTop 2] with n h1 hn
    refine lt_of_le_of_lt ?_ h1
    refine ENNReal.div_le_of_le_mul' ?_
    rw [mul_add]
    have hn1 : 1 ≤ n := le_trans one_le_two hn
    refine (tail_le_add_tsum_late hV hn1 _ hη).trans (add_le_add ?_ ?_)
    · exact early_negligible hn t hδ0 hδ1
    · rw [add_sub_assoc]; exact tsum_late_upper hV hn1 _

end

end RiveroTailOscillation
