import Conjectures.RiveroTailOscillation.Functionals

/-!
# The compound Poisson process

`proc t ω` is the position of the walk after the jumps up to time `t`. We prove joint
measurability, the path properties, and independence and stationarity of the increments. The last
two follow from the construction: given that exactly `n` jumps occur up to time `s`, the remaining
waiting time of the next jump is again exponential (`lintegral_fresh`), so the part of the sample
after time `s` is a new sample (`fiber`).
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace RiveroTailOscillation

noncomputable section

/-- A real Lévy process with time in `ℝ`, started at zero. This is the definition of the mission
`rivero-tail-equivalence`: joint measurability, almost surely `X 0 = 0` and right-continuous paths
with left limits on `[0, ∞)`, and the product formula which expresses that `X (s + t) - X s` is
independent of the values at finitely many times up to `s` and has the law of `X t`. -/
def levy {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : ℝ → Ω → ℝ) : Prop :=
  Measurable (fun p : ℝ × Ω => X p.1 p.2) ∧
  (∀ᵐ ω ∂μ, X 0 ω = 0 ∧
    (∀ t : ℝ, 0 ≤ t → Tendsto (fun u => X u ω) (𝓝[>] t) (𝓝 (X t ω))) ∧
    (∀ t : ℝ, 0 < t → ∃ y, Tendsto (fun u => X u ω) (𝓝[<] t) (𝓝 y))) ∧
  ∀ (s t : ℝ), 0 ≤ s → 0 ≤ t →
    ∀ (k : ℕ) (u : Fin k → ℝ), (∀ i, u i ∈ Set.Icc 0 s) →
    ∀ (A : Set (Fin k → ℝ)) (B : Set ℝ), MeasurableSet A → MeasurableSet B →
      μ {ω | (fun i => X (u i) ω) ∈ A ∧ X (s+t) ω - X s ω ∈ B} =
        μ {ω | (fun i => X (u i) ω) ∈ A} * μ {ω | X t ω ∈ B}

/-- The number of jumps up to time `t`. -/
def count (t : ℝ) (ω : Sample) : ℕ := sInf {n | t < time (n + 1) ω}

/-- The compound Poisson process. -/
def proc (t : ℝ) (ω : Sample) : ℝ := walk (count t ω) ω

/-! ### Measurability -/

lemma measurable_count : Measurable fun p : ℝ × Sample ↦ count p.1 p.2 := by
  have hm : ∀ n, MeasurableSet {p : ℝ × Sample | p.1 < time (n + 1) p.2} := fun n ↦
    measurableSet_lt (by fun_prop) (by fun_prop)
  refine measurable_to_countable' fun n ↦ ?_
  have he : (fun p : ℝ × Sample ↦ count p.1 p.2) ⁻¹' {n} =
      ({p | p.1 < time (n + 1) p.2} ∩ ⋂ m ∈ Finset.range n, {p | p.1 < time (m + 1) p.2}ᶜ) ∪
        (if n = 0 then ⋂ m, {p | p.1 < time (m + 1) p.2}ᶜ else ∅) := by
    ext p
    simp only [mem_preimage, mem_singleton_iff, mem_union, mem_inter_iff, mem_ofPred_eq,
      mem_iInter, mem_compl_iff, Finset.mem_range]
    constructor
    · intro h
      by_cases hne : {n | p.1 < time (n + 1) p.2}.Nonempty
      · left
        rw [count] at h
        exact ⟨h ▸ Nat.sInf_mem hne, fun m hm ↦ Nat.notMem_of_lt_sInf (h ▸ hm)⟩
      · right
        rw [not_nonempty_iff_eq_empty] at hne
        have h0 : n = 0 := by rw [← h, count, hne, Nat.sInf_empty]
        rw [ite_eq_left h0]
        simp only [mem_iInter, mem_compl_iff, mem_ofPred_eq]
        exact fun m hm ↦ (hne ▸ hm : m ∈ (∅ : Set ℕ))
    · rintro (⟨h1, h2⟩ | h)
      · exact le_antisymm (Nat.sInf_le h1)
          (le_csInf ⟨n, h1⟩ fun m hm ↦ not_lt.1 fun hlt ↦ h2 m hlt hm)
      · split_ifs at h with h0
        · simp only [mem_iInter, mem_compl_iff, mem_ofPred_eq] at h
          rw [h0, count, show {n | p.1 < time (n + 1) p.2} = ∅ from
            eq_empty_of_forall_notMem h, Nat.sInf_empty]
        · exact h.elim
  rw [he]
  refine ((hm n).inter (Finset.measurableSet_biInter _ fun m _ ↦ (hm m).compl)).union ?_
  split_ifs
  · exact MeasurableSet.iInter fun m ↦ (hm m).compl
  · exact MeasurableSet.empty

lemma measurable_proc : Measurable fun p : ℝ × Sample ↦ proc p.1 p.2 := by
  have h : Measurable fun q : ℕ × Sample ↦ walk q.1 q.2 :=
    measurable_from_prod_countable_right fun n ↦ measurable_walk n
  exact h.comp (measurable_count.prodMk measurable_snd)

@[fun_prop] lemma measurable_proc_right (t : ℝ) : Measurable (proc t) :=
  measurable_proc.comp measurable_prodMk_left

@[fun_prop] lemma measurable_count_right (t : ℝ) : Measurable (count t) :=
  measurable_count.comp measurable_prodMk_left

/-! ### Regular samples -/

/-- The waiting times are positive and their sums diverge. -/
structure Good (ω : Sample) : Prop where
  pos : ∀ i, 0 < (ω i).1
  lim : Tendsto (fun n ↦ time n ω) atTop atTop

lemma lintegral_exp_neg : ∫⁻ w, ex (-w) ∂expMeasure 1 = 2⁻¹ := by
  have hd : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  have hm : ∀ r, Measurable (exponentialPDF r) := fun r ↦ by unfold exponentialPDF; fun_prop
  have h2 : ∀ w, exponentialPDF 2 w = 2 * (exponentialPDF 1 w * ex (-w)) := fun w ↦ by
    rcases le_or_gt 0 w with h | h
    · rw [exponentialPDF_of_nonneg h, exponentialPDF_of_nonneg h, ex,
        ← ENNReal.ofReal_mul (by positivity), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num), one_mul, one_mul, ← Real.exp_add]
      congr 3; ring
    · simp [exponentialPDF_of_neg h]
  have h1 := lintegral_exponentialPDF_eq_one (r := 2) two_pos
  simp_rw [h2] at h1
  have hp : Measurable fun w ↦ exponentialPDF 1 w * ex (-w) := (hm 1).mul (by fun_prop)
  rw [lintegral_const_mul _ hp] at h1
  rw [hd, lintegral_withDensity_eq_lintegral_mul _ (hm 1) (by fun_prop)]
  exact ENNReal.eq_inv_of_mul_eq_one_left (by rw [mul_comm]; exact h1)

lemma ae_good : ∀ᵐ ω ∂law, Good ω := by
  have h1 : ∀ i, ∀ᵐ ω ∂law, 0 < (ω i).1 := fun i ↦ by
    have h0 : ∀ᵐ q ∂markLaw, 0 < q.1 := by
      have : ∀ᵐ w ∂expMeasure 1, 0 < w := by
        rw [ae_iff]; simpa [Iic] using expMeasure_nonpos
      exact Measure.quasiMeasurePreserving_fst.ae this
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ markLaw) i).quasiMeasurePreserving.ae h0
  have h2 : ∫⁻ ω, ∑' i, ex (-time i ω) ∂law ≠ ⊤ := by
    rw [lintegral_tsum fun i ↦ by fun_prop]
    have : ∀ i, ∫⁻ ω, ex (-time i ω) ∂law = 2⁻¹ ^ i := fun i ↦ by
      have h := lintegral_prod_first (f := fun w _ ↦ ex (-w)) (by fun_prop) i
      rw [lintegral_exp_neg] at h
      simp only [lintegral_const, measure_univ, mul_one] at h
      rw [← h]
      refine lintegral_congr fun ω ↦ ?_
      clear h
      induction i with
      | zero => simp
      | succ i ih => rw [time_succ, neg_add, ex_add, ih, Finset.prod_range_succ]
    simp_rw [this]
    rw [ENNReal.tsum_geometric]; simp
  filter_upwards [ae_all_iff.2 h1, ae_lt_top (Measurable.tsum fun i ↦ by fun_prop) h2]
    with ω hω hs
  refine ⟨hω, tendsto_atTop.2 fun c ↦ ?_⟩
  filter_upwards [(ENNReal.tendsto_atTop_zero_of_tsum_ne_top hs.ne).eventually_lt_const
    (ex_pos (-c))] with i hi
  have := ex_lt.1 hi
  linarith

variable {ω ω' : Sample}

lemma Good.strictMono (h : Good ω) : StrictMono fun n ↦ time n ω :=
  strictMono_nat_of_lt_succ fun n ↦ by rw [time_succ]; linarith [h.pos n]

lemma Good.count_eq (h : Good ω) {n : ℕ} {t : ℝ} (h1 : time n ω ≤ t) (h2 : t < time (n + 1) ω) :
    count t ω = n := by
  refine le_antisymm (Nat.sInf_le h2) (le_csInf ⟨n, h2⟩ fun m hm ↦ ?_)
  have hm' : time n ω < time (m + 1) ω := h1.trans_lt hm
  have := h.strictMono.lt_iff_lt.1 hm'
  omega

lemma Good.exists_lt (h : Good ω) (t : ℝ) : {n | t < time (n + 1) ω}.Nonempty := by
  obtain ⟨n, hn⟩ := (h.lim.eventually_gt_atTop t).exists
  exact ⟨n, hn.trans (h.strictMono (Nat.lt_succ_self n))⟩

lemma Good.count_mem (h : Good ω) {t : ℝ} (ht : 0 ≤ t) :
    time (count t ω) ω ≤ t ∧ t < time (count t ω + 1) ω := by
  refine ⟨?_, Nat.sInf_mem (h.exists_lt t)⟩
  rcases Nat.eq_zero_or_pos (count t ω) with h0 | h0
  · rw [h0, time_zero]; exact ht
  · have := Nat.notMem_of_lt_sInf (show count t ω - 1 < count t ω by omega)
    simp only [mem_ofPred_eq, not_lt] at this
    rwa [Nat.sub_add_cancel h0] at this

lemma Good.count_eq_iff (h : Good ω) {n : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    count t ω = n ↔ time n ω ≤ t ∧ t < time (n + 1) ω :=
  ⟨fun hc ↦ hc ▸ h.count_mem ht, fun hc ↦ h.count_eq hc.1 hc.2⟩

lemma Good.proc_eq (h : Good ω) {n : ℕ} {t : ℝ} (h1 : time n ω ≤ t) (h2 : t < time (n + 1) ω) :
    proc t ω = walk n ω := by rw [proc, h.count_eq h1 h2]

lemma Good.splice (h : Good ω) (h' : Good ω') (n : ℕ) : Good (splice n ω ω') := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · unfold RiveroTailOscillation.splice
    split_ifs
    · exact h.pos i
    · exact h'.pos _
  · rw [← tendsto_add_atTop_iff_nat n]
    simp_rw [add_comm _ n, time_splice_add]
    exact tendsto_atTop_add_const_left _ _ h'.lim

/-! ### Paths -/

lemma Good.proc_zero (h : Good ω) : proc 0 ω = 0 := by
  rw [h.proc_eq (n := 0) (by simp) (by rw [time_succ]; simpa using h.pos 0), walk_zero]

lemma Good.tendsto_right (h : Good ω) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun u ↦ proc u ω) (𝓝[>] t) (𝓝 (proc t ω)) := by
  obtain ⟨h1, h2⟩ := h.count_mem ht
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT h2] with u hu
  rw [h.proc_eq h1 h2, h.proc_eq (h1.trans hu.1.le) hu.2]

lemma Good.tendsto_left (h : Good ω) {t : ℝ} (ht : 0 < t) :
    ∃ y, Tendsto (fun u ↦ proc u ω) (𝓝[<] t) (𝓝 y) := by
  have hne : ∃ n, t ≤ time (n + 1) ω := (h.exists_lt t).imp fun n hn ↦ le_of_lt hn
  classical
  have h2 := Nat.find_spec hne
  set n := Nat.find hne with hn
  have h1 : time n ω < t := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [h0, time_zero]; exact ht
    · have := Nat.find_min hne (show n - 1 < n by omega)
      rwa [Nat.sub_add_cancel h0, not_le] at this
  refine ⟨walk n ω, tendsto_const_nhds.congr' ?_⟩
  filter_upwards [Ioo_mem_nhdsLT h1] with u hu
  rw [h.proc_eq hu.1.le (hu.2.trans_le h2)]

/-- The process tends to `-∞` when the walk does. -/
lemma Good.tendsto_proc (h : Good ω) (hw : Tendsto (fun j ↦ walk j ω) atTop atBot) :
    Tendsto (fun t ↦ proc t ω) atTop atBot := by
  refine hw.comp (tendsto_atTop.2 fun n ↦ ?_)
  filter_upwards [eventually_ge_atTop (time n ω), eventually_ge_atTop 0] with t h1 h0
  have := h1.trans_lt (h.count_mem h0).2
  have := h.strictMono.lt_iff_lt.1 this
  omega

/-- Exceeding the level `x` in terms of the skeleton. -/
lemma Good.exists_lt_proc_iff (h : Good ω) (x : ℝ) :
    (∃ t : ℝ, 0 < t ∧ x < proc t ω) ↔ ex x < supV ω := by
  rw [supV, lt_iSup_iff]
  constructor
  · rintro ⟨t, _, h1⟩
    exact ⟨count t ω, ex_lt.2 h1⟩
  · rintro ⟨n, hn⟩
    have h1 : time n ω < time (n + 1) ω := h.strictMono (Nat.lt_succ_self n)
    have h0 : 0 ≤ time n ω := by
      have := h.strictMono.monotone (Nat.zero_le n); simpa using this
    refine ⟨(time n ω + time (n + 1) ω) / 2, by linarith, ?_⟩
    rw [h.proc_eq (n := n) (by linarith) (by linarith)]
    exact ex_lt.1 hn

/-- The exponential functional in terms of the skeleton. -/
lemma Good.lintegral_proc (h : Good ω) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (proc t ω)) = intV ω := by
  have hU : Ici (0 : ℝ) = ⋃ n, Ico (time n ω) (time (n + 1) ω) := by
    ext t
    simp only [mem_Ici, mem_iUnion, mem_Ico]
    constructor
    · exact fun ht ↦ ⟨_, h.count_mem ht⟩
    · rintro ⟨n, h1, _⟩
      have := h.strictMono.monotone (Nat.zero_le n)
      simp only [time_zero] at this
      exact this.trans h1
  have hd : Pairwise (Function.onFun Disjoint fun n ↦ Ico (time n ω) (time (n + 1) ω)) := by
    intro i j hij
    refine Set.disjoint_left.2 fun t h1 h2 ↦ hij ?_
    rw [← h.count_eq h1.1 h1.2, ← h.count_eq h2.1 h2.2]
  rw [setLIntegral_congr Ioi_ae_eq_Ici, hU, lintegral_iUnion (fun _ ↦ measurableSet_Ico) hd, intV]
  refine tsum_congr fun n ↦ ?_
  rw [setLIntegral_congr_fun measurableSet_Ico (g := fun _ ↦ ex (walk n ω))
    fun t ht ↦ by simp only [h.proc_eq ht.1 ht.2, ex]]
  rw [setLIntegral_const, Real.volume_Ico, time_succ, add_sub_cancel_left]

/-! ### The part of the path before time `s` -/

/-- The position at time `u` computed from the first `n` pairs. -/
def frozen (n : ℕ) (u : ℝ) (ω : Sample) : ℝ :=
  ∑ i ∈ Finset.range n, if time (i + 1) ω ≤ u then jump (ω i).2 else 0

lemma frozen_splice (n : ℕ) (u : ℝ) (ω ω' : Sample) :
    frozen n u (splice n ω ω') = frozen n u ω :=
  Finset.sum_congr rfl fun i hi ↦ by
    have hi' := Finset.mem_range.1 hi
    rw [time_splice_le (Nat.succ_le_of_lt hi'), splice_lt hi']

lemma measurable_frozen (n : ℕ) (u : ℝ) : Measurable (frozen n u) := by
  refine Finset.measurable_sum _ fun i _ ↦ Measurable.ite
    (measurableSet_le (by fun_prop) measurable_const)
    (measurable_jump.comp (measurable_snd.comp (measurable_pi_apply i))) measurable_const

lemma Good.proc_eq_frozen (h : Good ω) {n : ℕ} {u : ℝ} (hu : 0 ≤ u) (h2 : u < time (n + 1) ω) :
    proc u ω = frozen n u ω := by
  obtain ⟨h3, h4⟩ := h.count_mem hu
  set m := count u ω with hm
  have hmn : m ≤ n := by have := h.strictMono.lt_iff_lt.1 (h3.trans_lt h2); omega
  rw [h.proc_eq h3 h4, frozen, ← Finset.sum_filter, walk]
  refine Finset.sum_congr (Finset.ext fun i ↦ ?_) fun _ _ ↦ rfl
  simp only [Finset.mem_range, Finset.mem_filter]
  constructor
  · exact fun hi ↦ ⟨hi.trans_le hmn, (h.strictMono.monotone (Nat.succ_le_of_lt hi)).trans h3⟩
  · rintro ⟨_, hi⟩
    have := h.strictMono.lt_iff_lt.1 (hi.trans_lt h4)
    omega

/-! ### The part of the path after time `s` -/

/-- Reduce the first waiting time by `r`. -/
def reduce (r : ℝ) (ω : Sample) : Sample := fun i ↦ if i = 0 then ((ω 0).1 - r, (ω 0).2) else ω i

lemma measurable_reduce (r : ℝ) : Measurable (reduce r) := by
  refine Measurable.of_eval fun i ↦ ?_
  by_cases h : i = 0
  · simp only [reduce, h, ite_true]; fun_prop
  · simp only [reduce, h, ite_false]; fun_prop

lemma walk_reduce (r : ℝ) (j : ℕ) (ω : Sample) : walk j (reduce r ω) = walk j ω :=
  Finset.sum_congr rfl fun i _ ↦ by
    by_cases h : i = 0
    · subst h; simp [reduce]
    · simp [reduce, h]

lemma time_reduce (r : ℝ) (j : ℕ) (ω : Sample) :
    time (j + 1) (reduce r ω) = time (j + 1) ω - r := by
  rw [time, Finset.sum_range_succ', time, Finset.sum_range_succ']
  simp [reduce, add_sub_assoc]

lemma Good.reduce (h : Good ω) {r : ℝ} (hr : r < (ω 0).1) : Good (reduce r ω) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · by_cases hi : i = 0
    · subst hi; simpa [RiveroTailOscillation.reduce] using hr
    · simpa [RiveroTailOscillation.reduce, hi] using h.pos i
  · rw [← tendsto_add_atTop_iff_nat 1]
    simp_rw [time_reduce, sub_eq_add_neg]
    exact tendsto_atTop_add_const_right _ _ ((tendsto_add_atTop_iff_nat 1).2 h.lim)

/-- The exponential law has no memory. -/
lemma lintegral_exp_shift {f : ℝ → ℝ≥0∞} (hf : Measurable f) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ w, (Ioi r).indicator 1 w * f (w - r) ∂expMeasure 1 =
      ex (-r) * ∫⁻ w, f w ∂expMeasure 1 := by
  have hd : expMeasure 1 = volume.withDensity (exponentialPDF 1) := rfl
  have hm : Measurable (exponentialPDF 1) := by unfold exponentialPDF; fun_prop
  have hp : Measurable fun w ↦ (Ioi r).indicator 1 w * f (w - r) :=
    (measurable_one.indicator measurableSet_Ioi).mul (by fun_prop)
  rw [hd, lintegral_withDensity_eq_lintegral_mul _ hm hp,
    lintegral_withDensity_eq_lintegral_mul _ hm hf, ← lintegral_const_mul _ (hm.mul hf),
    ← lintegral_add_right_eq_self _ r]
  refine lintegral_congr_ae ?_
  have h0 : ∀ᵐ w : ℝ, w ≠ 0 := by simp [ae_iff]
  filter_upwards [h0] with w hw
  simp only [Pi.mul_apply, add_sub_cancel_right]
  rcases lt_or_gt_of_ne hw with h | h
  · rw [exponentialPDF_of_neg h, indicator_of_notMem (by simp [h.le])]; simp
  · rw [exponentialPDF_of_nonneg h.le, exponentialPDF_of_nonneg (by linarith),
      indicator_of_mem (by simpa using h), Pi.one_apply, ex]
    simp only [one_mul]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3; ring

/-- Given that the first waiting time exceeds `r`, the reduced sample is a new sample. -/
lemma lintegral_fresh {G : Sample → ℝ≥0∞} (hG : Measurable G) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ ω, (Ioi r).indicator 1 (ω 0).1 * G (reduce r ω) ∂law = ex (-r) * ∫⁻ ω, G ω ∂law := by
  set H : ℝ → ℕ → ℝ≥0∞ := fun w k ↦ ∫⁻ ω', G (splice 1 (fun _ ↦ (w, k)) ω') ∂law with hH
  have hHm : Measurable fun p : ℝ × ℕ ↦ H p.1 p.2 := by
    have h1 : Measurable fun q : (ℝ × ℕ) × Sample ↦ ((fun _ ↦ q.1, q.2) : Sample × Sample) :=
      (Measurable.of_eval fun _ ↦ measurable_fst).prodMk measurable_snd
    exact (hG.comp ((measurable_splice 1).comp h1)).lintegral_prod_right'
  have hsp : ∀ (ω ω' : Sample), splice 1 ω ω' = splice 1 (fun _ ↦ ((ω 0).1, (ω 0).2)) ω' := by
    intro ω ω'
    funext i
    by_cases h : i < 1
    · obtain rfl : i = 0 := by omega
      simp [splice]
    · simp [splice, h]
  have hred : ∀ (ω ω' : Sample), reduce r (splice 1 ω ω') =
      splice 1 (fun _ ↦ ((ω 0).1 - r, (ω 0).2)) ω' := by
    intro ω ω'
    funext i
    by_cases h : i = 0
    · subst h; simp [splice, reduce]
    · simp [splice, reduce, h]
  have hind : Measurable fun ω : Sample ↦ (Ioi r).indicator (1 : ℝ → ℝ≥0∞) (ω 0).1 :=
    (measurable_one.indicator measurableSet_Ioi).comp (by fun_prop)
  have e1 : ∫⁻ ω, G ω ∂law = ∫⁻ k, ∫⁻ w, H w k ∂expMeasure 1 ∂labelLaw := by
    rw [lintegral_splice 1 hG, ← lintegral_first hHm]
    exact lintegral_congr fun ω ↦ lintegral_congr fun ω' ↦ by rw [hsp]
  have e2 : ∫⁻ ω, (Ioi r).indicator 1 (ω 0).1 * G (reduce r ω) ∂law =
      ∫⁻ k, ∫⁻ w, (Ioi r).indicator 1 w * H (w - r) k ∂expMeasure 1 ∂labelLaw := by
    have hp : Measurable fun ω ↦ (Ioi r).indicator 1 (ω 0).1 * G (reduce r ω) :=
      hind.mul (hG.comp (measurable_reduce r))
    rw [lintegral_splice 1 hp,
      ← lintegral_first (f := fun w k ↦ (Ioi r).indicator 1 w * H (w - r) k)]
    · refine lintegral_congr fun ω ↦ ?_
      rw [hH, ← lintegral_const_mul]
      · refine lintegral_congr fun ω' ↦ ?_
        rw [hred, splice_lt one_pos]
      · exact hG.comp ((measurable_splice 1).comp measurable_prodMk_left)
    · exact ((measurable_one.indicator measurableSet_Ioi).comp measurable_fst).mul
        (hHm.comp (by fun_prop : Measurable fun p : ℝ × ℕ ↦ (p.1 - r, p.2)))
  rw [e1, e2, ← lintegral_const_mul]
  · refine lintegral_congr fun k ↦ ?_
    exact lintegral_exp_shift (hHm.comp measurable_prodMk_right) hr
  · exact measurable_of_countable _

/-- On the event that `n` jumps occur up to time `s`, the increment after `s` is the position of
the process built from the reduced second sample. -/
lemma increment_splice (h : Good ω) (h' : Good ω') {n : ℕ} {s t : ℝ} (ht : 0 ≤ t)
    (h1 : time n ω ≤ s) (h2 : s - time n ω < (ω' 0).1) :
    proc (s + t) (splice n ω ω') - proc s (splice n ω ω') =
      proc t (reduce (s - time n ω) ω') := by
  have hg := h.splice h' n
  have hr := h'.reduce h2
  set r := s - time n ω with hrdef
  have hr0 : 0 ≤ r := sub_nonneg.2 h1
  obtain ⟨h3, h4⟩ := hr.count_mem ht
  set m := count t (reduce r ω') with hm
  have hs : proc s (splice n ω ω') = walk n ω := by
    rw [hg.proc_eq (n := n), walk_splice_le le_rfl]
    · rwa [time_splice_le le_rfl]
    · rw [time_splice_add, time_succ, time_zero]; linarith
  have hst : proc (s + t) (splice n ω ω') = walk (n + m) (splice n ω ω') := by
    refine hg.proc_eq ?_ ?_
    · rw [time_splice_add]
      cases hc : m with
      | zero => rw [time_zero]; linarith
      | succ m' => rw [hc, time_reduce] at h3; linarith
    · rw [add_assoc, time_splice_add]
      rw [time_reduce] at h4; linarith
  rw [hs, hst, walk_splice_add, hr.proc_eq h3 h4, walk_reduce]; ring

/-- The Markov property on the event that exactly `n` jumps occur up to time `s`. -/
lemma fiber {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) {k : ℕ} {u : Fin k → ℝ}
    (hu : ∀ i, u i ∈ Icc 0 s) {A : Set (Fin k → ℝ)} (hA : MeasurableSet A) (n : ℕ) :
    ∃ c : ℝ≥0∞, ∀ B : Set ℝ, MeasurableSet B →
      law {ω | count s ω = n ∧ (fun i ↦ proc (u i) ω) ∈ A ∧ proc (s + t) ω - proc s ω ∈ B} =
        c * law {ω | proc t ω ∈ B} := by
  set D : Set Sample := {ω | time n ω ≤ s ∧ (fun i ↦ frozen n (u i) ω) ∈ A} with hD
  have hDm : MeasurableSet D :=
    (measurableSet_le (measurable_time n) measurable_const).inter
      ((Measurable.of_eval fun i ↦ measurable_frozen n (u i)) hA)
  refine ⟨∫⁻ ω, D.indicator 1 ω * ex (-(s - time n ω)) ∂law, fun B hB ↦ ?_⟩
  have hEm : MeasurableSet {ω | count s ω = n ∧ (fun i ↦ proc (u i) ω) ∈ A ∧
      proc (s + t) ω - proc s ω ∈ B} :=
    (measurable_count_right s (measurableSet_singleton n)).inter
      (((Measurable.of_eval fun i ↦ measurable_proc_right (u i)) hA).inter
        (((measurable_proc_right (s + t)).sub (measurable_proc_right s)) hB))
  have hBm : MeasurableSet {ω | proc t ω ∈ B} := measurable_proc_right t hB
  have hp : Measurable fun ω ↦ D.indicator 1 ω * ex (-(s - time n ω)) :=
    (measurable_one.indicator hDm).mul (by fun_prop)
  rw [← lintegral_indicator_one hEm, lintegral_splice n (measurable_one.indicator hEm),
    ← lintegral_mul_const _ hp]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_good] with ω hω
  by_cases hωD : ω ∈ D
  · have hr0 : 0 ≤ s - time n ω := sub_nonneg.2 hωD.1
    rw [indicator_of_mem hωD, Pi.one_apply, one_mul, ← lintegral_indicator_one hBm,
      ← lintegral_fresh (measurable_one.indicator hBm) hr0]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_good] with ω' hω'
    have hg := hω.splice hω' n
    have hc : count s (splice n ω ω') = n ↔ s - time n ω < (ω' 0).1 := by
      rw [hg.count_eq_iff hs, time_splice_le le_rfl, time_splice_add, time_succ, time_zero]
      constructor
      · intro h; linarith [h.2]
      · intro h; exact ⟨hωD.1, by linarith⟩
    by_cases hw : s - time n ω < (ω' 0).1
    · have hiff : (splice n ω ω' ∈ {ω | count s ω = n ∧ (fun i ↦ proc (u i) ω) ∈ A ∧
          proc (s + t) ω - proc s ω ∈ B}) ↔
          reduce (s - time n ω) ω' ∈ {ω | proc t ω ∈ B} := by
        simp only [mem_ofPred_eq, increment_splice hω hω' ht hωD.1 hw]
        refine ⟨fun h ↦ h.2.2, fun h ↦ ⟨hc.2 hw, ?_, h⟩⟩
        have hlt := ((hg.count_eq_iff hs).1 (hc.2 hw)).2
        have : (fun i ↦ proc (u i) (splice n ω ω')) = fun i ↦ frozen n (u i) ω := by
          funext i
          rw [hg.proc_eq_frozen (hu i).1 ((hu i).2.trans_lt hlt), frozen_splice]
        rw [this]; exact hωD.2
      rw [indicator_of_mem (show (ω' 0).1 ∈ Ioi _ from hw), Pi.one_apply, one_mul]
      by_cases hB' : reduce (s - time n ω) ω' ∈ {ω | proc t ω ∈ B}
      · rw [indicator_of_mem hB', indicator_of_mem (hiff.2 hB')]; rfl
      · rw [indicator_of_notMem hB', indicator_of_notMem fun h ↦ hB' (hiff.1 h)]
    · rw [indicator_of_notMem (fun h ↦ hw (hc.1 h.1)),
        indicator_of_notMem (show (ω' 0).1 ∉ Ioi _ from hw), zero_mul]
  · rw [indicator_of_notMem hωD, zero_mul, zero_mul]
    refine (lintegral_congr_ae ?_).trans lintegral_zero
    filter_upwards [ae_good] with ω' hω'
    have hg := hω.splice hω' n
    refine indicator_of_notMem (fun h ↦ hωD ?_) _
    obtain ⟨h1, h2⟩ := (hg.count_eq_iff hs).1 h.1
    refine ⟨by rwa [time_splice_le le_rfl] at h1, ?_⟩
    have : (fun i ↦ proc (u i) (splice n ω ω')) = fun i ↦ frozen n (u i) ω := by
      funext i
      rw [hg.proc_eq_frozen (hu i).1 ((hu i).2.trans_lt h2), frozen_splice]
    rw [← this]; exact h.2.1

/-- `proc` is a Lévy process. -/
theorem levy_proc : levy law proc := by
  refine ⟨measurable_proc, ?_, ?_⟩
  · filter_upwards [ae_good] with ω hω
    exact ⟨hω.proc_zero, fun t ht ↦ hω.tendsto_right ht, fun t ht ↦ hω.tendsto_left ht⟩
  · intro s t hs ht k u hu A B hA hB
    have hsum : ∀ E : Set Sample, MeasurableSet E →
        law E = ∑' n, law {ω | count s ω = n ∧ ω ∈ E} := fun E hE ↦ by
      rw [← measure_iUnion]
      · congr 1; ext ω; simp
      · exact fun i j hij ↦ Set.disjoint_left.2 fun ω h1 h2 ↦ hij (h1.1.symm.trans h2.1)
      · exact fun n ↦ (measurable_count_right s (measurableSet_singleton n)).inter hE
    have hAm : MeasurableSet {ω | (fun i ↦ proc (u i) ω) ∈ A} :=
      (Measurable.of_eval fun i ↦ measurable_proc_right (u i)) hA
    have hBm : MeasurableSet {ω | proc (s + t) ω - proc s ω ∈ B} :=
      ((measurable_proc_right (s + t)).sub (measurable_proc_right s)) hB
    choose c hc using fiber hs ht hu hA
    have h1 : law {ω | (fun i ↦ proc (u i) ω) ∈ A} = ∑' n, c n := by
      rw [hsum _ hAm]
      refine tsum_congr fun n ↦ ?_
      have := hc n univ .univ
      simpa using this
    rw [h1, ← ENNReal.tsum_mul_right]
    exact (hsum _ (hAm.inter hBm)).trans (tsum_congr fun n ↦ hc n B hB)

end

end RiveroTailOscillation
