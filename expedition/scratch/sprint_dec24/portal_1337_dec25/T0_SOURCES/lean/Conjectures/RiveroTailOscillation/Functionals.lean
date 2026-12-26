import Conjectures.RiveroTailOscillation.Tail
import Mathlib.NumberTheory.Real.Irrational

/-!
# The two functionals of the skeleton

`supV` is the exponential of the supremum of the walk and `intV` is the exponential functional
`∑ e^(S_j) w_j`. Both satisfy the hypotheses of `tendsto_tail_div` at `t = -1` and `t = 1`, and the
two profiles are compared there.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace RiveroTailOscillation

noncomputable section

/-- The exponential of the supremum of the walk. -/
def supV (ω : Sample) : ℝ≥0∞ := ⨆ j, ex (walk j ω)

/-- The exponential functional. -/
def intV (ω : Sample) : ℝ≥0∞ := ∑' j, ex (walk j ω) * ENNReal.ofReal (ω j).1

lemma early_univ (ω : Sample) : early univ ω = ∑' i, ctrl i ω := by
  simp [early, before_univ]

lemma ctrl_splice {i j : ℕ} (h : i < j) (ω ω' : Sample) : ctrl i (splice j ω ω') = ctrl i ω := by
  rw [ctrl, ctrl, walk_splice_le h.le, splice_lt h]

lemma ex_walk_le_ctrl (i : ℕ) (ω : Sample) : ex (walk i ω) ≤ ctrl i ω :=
  le_mul_of_one_le_right zero_le le_self_add

lemma isPathFunctional_supV : IsPathFunctional supV where
  measurable := Measurable.iSup fun j ↦ by fun_prop
  le_early ω := by
    rw [early_univ]
    exact iSup_le fun j ↦ (ex_walk_le_ctrl j ω).trans
      (ENNReal.le_tsum (f := fun i ↦ ctrl i ω) j)
  lower j ω ω' := by
    rw [supV, ENNReal.mul_iSup]
    refine iSup_le fun i ↦ ?_
    rw [← ex_add, ← walk_splice_add]
    exact le_iSup (fun i ↦ ex (walk i (splice j ω ω'))) (j + i)
  upper j ω ω' := by
    refine iSup_le fun i ↦ ?_
    rcases lt_or_ge i j with h | h
    · rw [walk_splice_le h.le]
      exact ((ex_walk_le_ctrl i ω).trans (Finset.single_le_sum (f := fun i ↦ ctrl i ω)
        (fun _ _ ↦ zero_le) (Finset.mem_range.2 h))).trans le_self_add
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [walk_splice_add, ex_add]
      exact (mul_le_mul' le_rfl (le_iSup (fun i ↦ ex (walk i ω')) k)).trans le_add_self

lemma intV_splice (j : ℕ) (ω ω' : Sample) : intV (splice j ω ω') =
    ∑ i ∈ Finset.range j, ex (walk i ω) * ENNReal.ofReal (ω i).1 + ex (walk j ω) * intV ω' := by
  rw [intV, ← Summable.sum_add_tsum_nat_add' (k := j) ENNReal.summable]
  congr 1
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' := Finset.mem_range.1 hi
    rw [walk_splice_le hi'.le, splice_lt hi']
  · rw [intV, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    rw [add_comm i j, walk_splice_add, splice_add, ex_add, mul_assoc]

lemma isPathFunctional_intV : IsPathFunctional intV where
  measurable := Measurable.tsum fun j ↦ by fun_prop
  le_early ω := by
    rw [early_univ]
    exact ENNReal.tsum_le_tsum fun j ↦ mul_le_mul' le_rfl le_add_self
  lower j ω ω' := by rw [intV_splice]; exact le_add_self
  upper j ω ω' := by
    rw [intV_splice]
    exact add_le_add (Finset.sum_le_sum fun i _ ↦ mul_le_mul' le_rfl le_add_self) le_rfl

/-! ### No atoms -/

lemma expMeasure_nonpos : expMeasure 1 (Iic 0) = 0 := by
  have h := ofReal_cdf (expMeasure 1) 0
  rw [cdf_expMeasure_eq one_pos] at h
  simpa using h.symm

lemma expMeasure_Ioi {x : ℝ} (hx : 0 ≤ x) : expMeasure 1 (Ioi x) = ex (-x) := by
  have h := ofReal_cdf (expMeasure 1) x
  rw [cdf_expMeasure_eq one_pos, ite_eq_left hx, one_mul] at h
  rw [← compl_Iic, prob_compl_eq_one_sub measurableSet_Iic, ← h, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (by simp [hx]), sub_sub_cancel]; rfl

instance : NullSingletonClass (expMeasure 1) := by
  have hd : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  rw [hd]; infer_instance

/-- The exponential functional has no atom at a positive finite point. -/
lemma intV_no_atom (y : ℝ) : law {ω | intV ω = ex y} = 0 := by
  have hm := isPathFunctional_intV.measurable
  have hA : MeasurableSet {ω | intV ω = ex y} := hm (measurableSet_singleton _)
  have key : ∀ c : ℝ≥0∞, expMeasure 1 {w | ENNReal.ofReal w + c = ex y} = 0 := fun c ↦ by
    refine measure_mono_null (t := Iic 0 ∪ {(ex y - c).toReal}) (fun w hw ↦ ?_)
      (measure_union_null expMeasure_nonpos (measure_singleton _))
    rcases le_or_gt w 0 with h | h
    · exact Or.inl h
    · right
      have hc : c ≠ ⊤ := ne_top_of_le_ne_top (ex_ne_top y) (le_add_self.trans (le_of_eq hw))
      rw [mem_singleton_iff, ← show ENNReal.ofReal w + c = ex y from hw,
        ENNReal.add_sub_cancel_right hc, ENNReal.toReal_ofReal h.le]
  rw [← lintegral_indicator_one hA, lintegral_splice 1 (measurable_one.indicator hA),
    lintegral_lintegral_swap
      (f := fun ω ω' ↦ {ω | intV ω = ex y}.indicator 1 (splice 1 ω ω'))
      ((measurable_one.indicator hA).comp (measurable_splice 1)).aemeasurable]
  refine (lintegral_congr fun ω' ↦ ?_).trans lintegral_zero
  have he : ∀ ω, {ω | intV ω = ex y}.indicator (1 : Sample → ℝ≥0∞) (splice 1 ω ω') =
      {p : ℝ × ℕ | ENNReal.ofReal p.1 + ex (jump p.2) * intV ω' = ex y}.indicator 1
        ((ω 0).1, (ω 0).2) := fun ω ↦ by
    have : intV (splice 1 ω ω') = ENNReal.ofReal (ω 0).1 + ex (jump (ω 0).2) * intV ω' := by
      rw [intV_splice]; simp [walk]
    simp only [indicator, mem_ofPred_eq, this, Pi.one_apply]
  have hs : MeasurableSet {p : ℝ × ℕ | ENNReal.ofReal p.1 + ex (jump p.2) * intV ω' = ex y} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  simp_rw [he]
  rw [lintegral_first (f := fun w k ↦ {p : ℝ × ℕ | ENNReal.ofReal p.1 + ex (jump p.2) * intV ω' =
    ex y}.indicator 1 (w, k)) (measurable_one.indicator hs)]
  refine (lintegral_congr fun k ↦ ?_).trans lintegral_zero
  have hk : MeasurableSet {w | ENNReal.ofReal w + ex (jump k) * intV ω' = ex y} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  exact (lintegral_indicator_one hk).trans (key _)

/-- Every position of the walk is an even integer minus a multiple of `drop`. -/
lemma walk_form (j : ℕ) (ω : Sample) : ∃ a c : ℕ, walk j ω = 2 * a - c * drop := by
  induction j with
  | zero => exact ⟨0, 0, by simp⟩
  | succ j ih =>
    obtain ⟨a, c, h⟩ := ih
    rw [walk_succ, h]
    cases hk : (ω j).2 with
    | zero => exact ⟨a, c + 1, by simp only [jump]; push_cast; ring⟩
    | succ k =>
      refine ⟨a + 2 ^ (k ^ 2 + 2 * k), c, ?_⟩
      simp only [jump, level]
      push_cast
      rw [show (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 by ring, pow_succ]; ring

/-- No sum of positions of the walk is an odd integer. -/
lemma walk_add_ne {t : ℤ} (ht : Odd t) (i j : ℕ) (ω ω' : Sample) : walk i ω' ≠ t - walk j ω := by
  intro h
  obtain ⟨a, c, h1⟩ := walk_form i ω'
  obtain ⟨a', c', h2⟩ := walk_form j ω
  obtain ⟨m, rfl⟩ := ht
  rw [h1, h2, drop] at h
  have h3 : ((32 * (c + c') : ℕ) : ℝ) * √2 = ((2 * (a + a') - (2 * m + 1) : ℤ) : ℝ) := by
    push_cast at h ⊢; linarith
  rcases Nat.eq_zero_or_pos (32 * (c + c')) with h0 | h0
  · rw [h0] at h3
    simp only [Nat.cast_zero, zero_mul] at h3
    have := (Int.cast_eq_zero (α := ℝ)).1 h3.symm
    omega
  · exact (irrational_sqrt_two.natCast_mul h0.ne').ne_int _ h3

/-- The supremum has no atoms at the relevant points: it is attained. -/
lemma supV_no_atom {t : ℤ} (ht : Odd t) (j : ℕ) (ω : Sample) :
    law {ω' | supV ω' = ex (t - walk j ω)} = 0 := by
  refine measure_mono_null (fun ω' hω' ↦ ?_) (ae_iff.1 ae_tendsto_walk)
  intro hlim
  set u := t - walk j ω
  have hle : ∀ i, ex (walk i ω') ≤ ex u := fun i ↦
    (le_iSup (fun i ↦ ex (walk i ω')) i).trans (le_of_eq hω')
  have hlt : ∀ i, ex (walk i ω') < ex u := fun i ↦
    lt_of_le_of_ne (hle i) fun h ↦ walk_add_ne ht i j ω ω'
      (le_antisymm (ex_le.1 h.le) (ex_le.1 h.ge))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_le_atBot (u - 1))
  set c := (Finset.range N).sup (fun i ↦ ex (walk i ω')) ⊔ ex (u - 1)
  have hc : c < ex u := by
    refine max_lt ((Finset.sup_lt_iff (ex_pos u)).2 fun i _ ↦ hlt i) (ex_lt.2 (by linarith))
  have : supV ω' ≤ c := iSup_le fun i ↦ by
    rcases lt_or_ge i N with h | h
    · exact (Finset.le_sup (f := fun i ↦ ex (walk i ω')) (Finset.mem_range.2 h)).trans le_sup_left
    · exact (ex_le.2 (hN i h)).trans le_sup_right
  exact absurd hω' (this.trans_lt hc).ne

/-! ### Limits at the two offsets -/

lemma tendsto_supV {t : ℤ} (ht : Odd t) :
    Tendsto (fun n ↦ tail supV (level n + t) / big n) atTop (𝓝 (profile supV t)) :=
  tendsto_tail_div isPathFunctional_supV fun j ↦ ae_of_all _ (supV_no_atom ht j)

lemma tendsto_intV (t : ℝ) :
    Tendsto (fun n ↦ tail intV (level n + t) / big n) atTop (𝓝 (profile intV t)) :=
  tendsto_tail_div isPathFunctional_intV fun _ ↦ ae_of_all _ fun _ ↦ intV_no_atom _

/-! ### Numerical comparison -/

lemma tail_le_profile (V : Sample → ℝ≥0∞) (t : ℝ) : tail V t ≤ profile V t := by
  refine le_trans (le_of_eq ?_) (ENNReal.le_tsum 0)
  simp

lemma profile_le {V : Sample → ℝ≥0∞} (hV : IsPathFunctional V) (t : ℝ) :
    profile V t ≤ tail V t + 8 * ex (-(t / 2)) * mom (1 / 2) univ := by
  rw [profile, tsum_eq_zero_add' ENNReal.summable]
  refine add_le_add (by simp) ?_
  calc _ ≤ ∑' j, 4 * ex (-(t / 2)) * mom (1 / 2) univ * mom (1 / 2) univ ^ j := by
        refine ENNReal.tsum_le_tsum fun j ↦ (lintegral_tail_shift_le hV t (j + 1)).trans ?_
        rw [pow_succ]; exact le_of_eq (by ring)
    _ ≤ 4 * ex (-(t / 2)) * mom (1 / 2) univ * 2 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        exact mul_le_mul' le_rfl (inv_one_sub_le mom_le)
    _ = _ := by ring

lemma one_le_profile_supV : 1 ≤ profile supV (-1) := by
  refine le_trans (le_of_eq ?_) (tail_le_profile _ _)
  have : {ω | ex (-1) < supV ω} = univ := eq_univ_of_forall fun ω ↦ by
    refine lt_of_lt_of_le (ex_lt.2 (by norm_num : (-1 : ℝ) < 0)) ?_
    have h : ex (walk 0 ω) ≤ supV ω := le_iSup (fun i ↦ ex (walk i ω)) 0
    simpa using h
  rw [tail, this, measure_univ]

lemma profile_intV_le : profile intV (-1) ≤ 9 := by
  refine (profile_le isPathFunctional_intV _).trans ?_
  have h1 : ex (-(-1 / 2)) ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := Real.exp_one_lt_d9
    have h2 : Real.exp (-(-1 / 2)) * Real.exp (-(-1 / 2)) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have := Real.exp_pos (-(-1 / 2))
    nlinarith
  calc _ ≤ (1 : ℝ≥0∞) + 8 * 2 * 2⁻¹ :=
        add_le_add prob_le_one (mul_le_mul' (mul_le_mul' le_rfl h1) mom_le)
    _ = 9 := by
        rw [mul_assoc, ENNReal.mul_inv_cancel (by simp) (by simp)]; norm_num

lemma tail_supV_one : tail supV 1 ≤ 2 * mom (1 / 2) univ := by
  have hsub : {ω | ex 1 < supV ω} ⊆ ⋃ i : ℕ, {ω | 1 ≤ ex (1 / 2 * walk (i + 1) ω)} := by
    intro ω hω
    obtain ⟨i, hi⟩ := lt_iSup_iff.1 (show ex 1 < ⨆ i, ex (walk i ω) from hω)
    have hi := ex_lt.1 hi
    cases i with
    | zero => simp at hi; linarith
    | succ i =>
      refine mem_iUnion.2 ⟨i, ?_⟩
      rw [mem_ofPred_eq, ← ex_zero, ex_le]; linarith
  calc _ ≤ ∑' i : ℕ, law {ω | 1 ≤ ex (1 / 2 * walk (i + 1) ω)} :=
        (measure_mono hsub).trans (measure_iUnion_le _)
    _ ≤ ∑' i, mom (1 / 2) univ * mom (1 / 2) univ ^ i := by
        refine ENNReal.tsum_le_tsum fun i ↦ ?_
        rw [← pow_succ', ← lintegral_walk]
        exact meas_le_lintegral₀ (by fun_prop) fun _ h ↦ h
    _ ≤ mom (1 / 2) univ * 2 := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
        exact mul_le_mul' le_rfl (inv_one_sub_le mom_le)
    _ = _ := mul_comm _ _

lemma profile_supV_le : profile supV 1 ≤ 20 * small := by
  refine (profile_le isPathFunctional_supV _).trans ?_
  have h1 : ex (-(1 / 2)) ≤ 1 := by rw [← ex_zero, ex_le]; norm_num
  calc _ ≤ 2 * mom (1 / 2) univ + 8 * 1 * mom (1 / 2) univ := by
        gcongr
        exact tail_supV_one
    _ = 10 * mom (1 / 2) univ := by ring
    _ ≤ 10 * (2 * small) := mul_le_mul' le_rfl mom_half
    _ = _ := by ring

lemma le_profile_intV : ENNReal.ofReal (1 / 27) ≤ profile intV 1 := by
  refine le_trans ?_ (tail_le_profile _ _)
  have hm : MeasurableSet (Ioi (Real.exp 1)) := measurableSet_Ioi
  have h1 : law {ω | Real.exp 1 < (ω 0).1} = ex (-Real.exp 1) := by
    rw [← expMeasure_Ioi (Real.exp_pos 1).le, ← lintegral_indicator_one hm,
      ← lintegral_wait (measurable_one.indicator hm)]
    exact (lintegral_indicator_one (measurableSet_lt measurable_const (by fun_prop))).symm
  calc _ ≤ ex (-Real.exp 1) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h := Real.exp_one_lt_d9
        have h3 : Real.exp (-3) ≤ Real.exp (-Real.exp 1) := Real.exp_le_exp.2 (by linarith)
        refine le_trans ?_ h3
        rw [Real.exp_neg, show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.exp_one_pow, one_div]
        refine inv_anti₀ (by positivity) ?_
        calc _ ≤ (3 : ℝ) ^ 3 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith) 3
          _ = _ := by norm_num
    _ = _ := h1.symm
    _ ≤ _ := measure_mono fun ω hω ↦ by
        have h2 : ex (walk 0 ω) * ENNReal.ofReal (ω 0).1 ≤ intV ω :=
          ENNReal.le_tsum (f := fun j ↦ ex (walk j ω) * ENNReal.ofReal (ω j).1) 0
        rw [walk_zero, ex_zero, one_mul] at h2
        refine lt_of_lt_of_le ?_ h2
        exact (ENNReal.ofReal_lt_ofReal_iff ((Real.exp_pos 1).trans hω)).2 hω

/-- Every level is exceeded by the first jump with positive probability. -/
lemma tail_supV_pos (x : ℝ) : 0 < tail supV x := by
  obtain ⟨k, hk⟩ := exists_nat_gt x
  have hk1 : x < level (k + 1) := by
    have h1 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
    have h2 : (2 : ℝ) ^ (k + 1) ≤ level (k + 1) :=
      pow_le_pow_right₀ (by norm_num) (by nlinarith)
    have h3 : ((k + 1 : ℕ) : ℝ) < 2 ^ (k + 1) := by exact_mod_cast h1
    push_cast at h3; linarith
  have h1 : law {ω | (ω 0).2 = k + 1} = big (k + 1) := by
    have h := lintegral_label (({k + 1} : Set ℕ).indicator 1)
    rw [lintegral_indicator_one (measurableSet_singleton _), labelLaw_singleton] at h
    rw [← prob_of_pos (by omega), ← h, ← lintegral_indicator_one]
    · rfl
    · exact (measurable_snd.comp (measurable_pi_apply 0)) (measurableSet_singleton (k + 1))
  refine (big_pos (k + 1)).trans_le (h1.symm.le.trans (measure_mono fun ω hω ↦ ?_))
  refine lt_of_lt_of_le ?_ (le_iSup (fun i ↦ ex (walk i ω)) 1)
  have : walk 1 ω = level (k + 1) := by
    simp only [mem_ofPred_eq] at hω
    simp [walk, hω, jump]
  rw [this, ex_lt]; exact hk1

end

end RiveroTailOscillation
