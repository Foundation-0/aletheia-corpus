import Ising.Shared.Analyticity.BlockDynamics.DynCoalesce

/-!
# Stage C of the Ott route: the law of the dynamics

* **C1** `ottDyn_global_stationary`: the global chain started from `μ_Λ` has law `μ_Λ` at every
  time.
* **C4** `ottDyn_blockUpdate_coalesce`, `ottDyn_blockUpdate_mean_sub_le`: `S` sweeps of a block
  started from two configurations that agree outside the block coincide with probability at least
  `1 - ε_S`, hence the mean of a spin after the block update is within `2 ε_S` of its mean under
  the block conditional measure `μ^σ_Q` (`ottBlock_gibbs`, stage B).

Here `ε_S = ottConst_epsS β l S = (1 - δ^b)^S`.

The file starts with the positivity of the weights (`ottConst_codeWeight_nonneg`,
`ottProb_weight_nonneg`) and the elementary properties of `ottProb_mean`, `ottProb_expect` and
`ottProb_prob` used by all later stages.
-/

namespace Ising3D

/-! ### Positivity of the weights and elementary properties of expectations -/

/-- `a ↦ e^a / (2 cosh a)` is nondecreasing. -/
theorem ottConst_exp_div_cosh_mono {a a' : ℝ} (h : a ≤ a') :
    Real.exp a / (2 * Real.cosh a) ≤ Real.exp a' / (2 * Real.cosh a') := by
  have hc : (0 : ℝ) < 2 * Real.cosh a := mul_pos two_pos (Real.cosh_pos a)
  have hc' : (0 : ℝ) < 2 * Real.cosh a' := mul_pos two_pos (Real.cosh_pos a')
  rw [div_le_div_iff₀ hc hc', Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp a * Real.exp (-a') ≤ Real.exp a' * Real.exp (-a) := by
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  nlinarith [h1]

/-- `e^a / (2 cosh a)` lies in `[0, 1]`. -/
theorem ottConst_exp_div_cosh_mem (a : ℝ) :
    0 ≤ Real.exp a / (2 * Real.cosh a) ∧ Real.exp a / (2 * Real.cosh a) ≤ 1 := by
  have hc : (0 : ℝ) < 2 * Real.cosh a := mul_pos two_pos (Real.cosh_pos a)
  refine ⟨(div_pos (Real.exp_pos a) hc).le, ?_⟩
  rw [div_le_one hc, Real.cosh_eq]
  linarith [Real.exp_pos (-a)]

/-- The heat-bath thresholds lie in `[0, 1]`. -/
theorem ottConst_thr_mem (β : ℝ) (k : ℤ) : 0 ≤ ottConst_thr β k ∧ ottConst_thr β k ≤ 1 := by
  unfold ottConst_thr
  split_ifs
  · exact ⟨le_rfl, zero_le_one⟩
  · exact ⟨zero_le_one, le_rfl⟩
  · exact ottConst_exp_div_cosh_mem _

/-- For `β ≥ 0` the heat-bath thresholds are nondecreasing: `p(k - 1) ≤ p(k)`. -/
theorem ottConst_thr_sub_one_le {β : ℝ} (hβ : 0 ≤ β) (k : ℤ) :
    ottConst_thr β (k - 1) ≤ ottConst_thr β k := by
  by_cases h1 : k - 1 ≤ -7
  · have e : ottConst_thr β (k - 1) = 0 := by simp only [ottConst_thr, h1, ↓reduceIte]
    rw [e]
    exact (ottConst_thr_mem β k).1
  · by_cases h2 : 7 ≤ k
    · have h3 : ¬k ≤ -7 := by omega
      have e : ottConst_thr β k = 1 := by simp only [ottConst_thr, h3, h2, ↓reduceIte]
      rw [e]
      exact (ottConst_thr_mem β (k - 1)).2
    · have h3 : ¬k ≤ -7 := by omega
      have h4 : ¬7 ≤ k - 1 := by omega
      simp only [ottConst_thr, h1, h2, h3, h4, ↓reduceIte]
      refine ottConst_exp_div_cosh_mono (mul_le_mul_of_nonneg_left ?_ hβ)
      push_cast
      linarith

/-- For `β ≥ 0` the heat-bath thresholds are nondecreasing, so the code weights are
nonnegative. -/
theorem ottConst_codeWeight_nonneg {β : ℝ} (hβ : 0 ≤ β) (j : Fin 14) :
    0 ≤ ottConst_codeWeight β j := by
  have h := ottConst_thr_sub_one_le hβ ((j : ℤ) - 6)
  have e : (j : ℤ) - 6 - 1 = (j : ℤ) - 7 := by ring
  rw [e] at h
  unfold ottConst_codeWeight
  linarith

/-- For `β ≥ 0` and `0 ≤ q ≤ 1` all the weights of the sample space are nonnegative. -/
theorem ottProb_weight_nonneg {β q : ℝ} (hβ : 0 ≤ β) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (Λ : Finset Site) (l S T : ℕ) (i : ottProb_idx Λ l S T) (a : ottProb_fiber Λ l S T i) :
    0 ≤ ottProb_weight β q Λ l S T i a := by
  rcases i with u | c | c
  · exact div_nonneg (Real.exp_pos _).le (partitionFn_pos _ _ _).le
  · change 0 ≤ if (show Bool from a) = true then q else 1 - q
    split_ifs <;> linarith
  · exact ottConst_codeWeight_nonneg hβ _

/-- The expectation is monotone (nonnegative weights). -/
theorem ottProb_mean_mono {β q : ℝ} (hβ : 0 ≤ β) (hq : 0 ≤ q) (hq1 : q ≤ 1) {Λ : Finset Site}
    {l S T : ℕ} {F G : ottProb_space Λ l S T → ℝ} (h : ∀ ω, F ω ≤ G ω) :
    ottProb_mean β q Λ l S T F ≤ ottProb_mean β q Λ l S T G :=
  Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (h ω)
    (Finset.prod_nonneg fun i _ ↦ ottProb_weight_nonneg hβ hq hq1 Λ l S T i (ω i))

/-- `‖E[F]‖ ≤ E[‖F‖]` (nonnegative weights). -/
theorem ottProb_norm_expect_le {β q : ℝ} (hβ : 0 ≤ β) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    {Λ : Finset Site} {l S T : ℕ} (F : ottProb_space Λ l S T → ℂ) :
    ‖ottProb_expect β q Λ l S T F‖ ≤ ottProb_mean β q Λ l S T fun ω ↦ ‖F ω‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ω _ ↦ le_of_eq ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (Finset.prod_nonneg fun i _ ↦ ottProb_weight_nonneg hβ hq hq1 Λ l S T i (ω i))]

/-- The probability of an event is the expectation of its indicator, for any decidability
instance. -/
theorem ottProb_prob_eq_mean (β q : ℝ) (Λ : Finset Site) (l S T : ℕ)
    (E : ottProb_space Λ l S T → Prop) [DecidablePred E] :
    ottProb_prob β q Λ l S T E = ottProb_mean β q Λ l S T fun ω ↦ if E ω then 1 else 0 := by
  unfold ottProb_prob
  congr 1
  funext ω
  by_cases h : E ω <;> simp [h]

/-- `E[c · 1_E] = c · P(E)`. -/
theorem ottProb_mean_const_mul_indicator (β q : ℝ) (Λ : Finset Site) (l S T : ℕ) (c : ℝ)
    (E : ottProb_space Λ l S T → Prop) [DecidablePred E] :
    ottProb_mean β q Λ l S T (fun ω ↦ c * if E ω then 1 else 0) =
      c * ottProb_prob β q Λ l S T E := by
  rw [ottProb_prob_eq_mean]
  unfold ottProb_mean
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun ω _ ↦ by ring

/-- Probabilities are monotone under inclusion of events (nonnegative weights). -/
theorem ottProb_prob_mono {β q : ℝ} (hβ : 0 ≤ β) (hq : 0 ≤ q) (hq1 : q ≤ 1) {Λ : Finset Site}
    {l S T : ℕ} {E E' : ottProb_space Λ l S T → Prop} (h : ∀ ω, E ω → E' ω) :
    ottProb_prob β q Λ l S T E ≤ ottProb_prob β q Λ l S T E' := by
  classical
  rw [ottProb_prob_eq_mean, ottProb_prob_eq_mean]
  refine ottProb_mean_mono hβ hq hq1 fun ω ↦ ?_
  by_cases hE : E ω
  · simp [hE, h ω hE]
  · by_cases hE' : E' ω <;> simp [hE, hE']

/-- Probabilities are nonnegative (nonnegative weights). -/
theorem ottProb_prob_nonneg {β q : ℝ} (hβ : 0 ≤ β) (hq : 0 ≤ q) (hq1 : q ≤ 1) {Λ : Finset Site}
    {l S T : ℕ} (E : ottProb_space Λ l S T → Prop) : 0 ≤ ottProb_prob β q Λ l S T E := by
  classical
  rw [ottProb_prob_eq_mean]
  refine Finset.sum_nonneg fun ω _ ↦ mul_nonneg
    (Finset.prod_nonneg fun i _ ↦ ottProb_weight_nonneg hβ hq hq1 Λ l S T i (ω i)) ?_
  change (0 : ℝ) ≤ if E ω then 1 else 0
  split_ifs <;> norm_num

/-- Probabilities are at most `1` (nonnegative weights). -/
theorem ottProb_prob_le_one {β q : ℝ} (hβ : 0 ≤ β) (hq : 0 ≤ q) (hq1 : q ≤ 1) {Λ : Finset Site}
    {l S T : ℕ} (E : ottProb_space Λ l S T → Prop) : ottProb_prob β q Λ l S T E ≤ 1 := by
  classical
  rw [ottProb_prob_eq_mean]
  refine (ottProb_mean_mono hβ hq hq1 (G := fun _ ↦ 1) fun ω ↦ ?_).trans
    (ottProb_mean_one β q Λ l S T).le
  split_ifs <;> norm_num

/-- **Union bound.** `P(∃ i ∈ s, E_i) ≤ Σ_{i ∈ s} P(E_i)` (nonnegative weights). -/
theorem ottProb_prob_exists_le_sum {β q : ℝ} (hβ : 0 ≤ β) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    {Λ : Finset Site} {l S T : ℕ} {ι : Type*} (s : Finset ι)
    (E : ι → ottProb_space Λ l S T → Prop) :
    ottProb_prob β q Λ l S T (fun ω ↦ ∃ i ∈ s, E i ω) ≤
      ∑ i ∈ s, ottProb_prob β q Λ l S T (E i) := by
  classical
  have hsum : ∑ i ∈ s, ottProb_prob β q Λ l S T (E i) =
      ottProb_mean β q Λ l S T fun ω ↦ ∑ i ∈ s, if E i ω then (1 : ℝ) else 0 := by
    simp only [ottProb_prob_eq_mean]
    unfold ottProb_mean
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun ω _ ↦ by rw [Finset.mul_sum]
  rw [hsum, ottProb_prob_eq_mean]
  refine ottProb_mean_mono hβ hq hq1 fun ω ↦ ?_
  have h0 : ∀ j ∈ s, (0 : ℝ) ≤ if E j ω then 1 else 0 := fun j _ ↦ by split_ifs <;> norm_num
  by_cases h : ∃ i ∈ s, E i ω
  · obtain ⟨i, hi, hE⟩ := h
    have h1 : (1 : ℝ) ≤ if E i ω then 1 else 0 := by simp [hE]
    rw [ite_eq_left (⟨i, hi, hE⟩ : ∃ i ∈ s, E i ω)]
    exact h1.trans (Finset.single_le_sum h0 hi)
  · rw [ite_eq_right h]
    exact Finset.sum_nonneg h0

/-- **Union bound for two events.** `P(E ∨ E') ≤ P(E) + P(E')` (nonnegative weights). -/
theorem ottProb_prob_or_le {β q : ℝ} (hβ : 0 ≤ β) (hq : 0 ≤ q) (hq1 : q ≤ 1)
    {Λ : Finset Site} {l S T : ℕ} (E E' : ottProb_space Λ l S T → Prop) :
    ottProb_prob β q Λ l S T (fun ω ↦ E ω ∨ E' ω) ≤
      ottProb_prob β q Λ l S T E + ottProb_prob β q Λ l S T E' := by
  have h := ottProb_prob_exists_le_sum hβ hq hq1 (Finset.univ : Finset Bool)
    (fun b ω ↦ if b = true then E ω else E' ω)
  rw [Fintype.sum_bool] at h
  refine (ottProb_prob_mono hβ hq hq1 fun ω hω ↦ ?_).trans h
  rcases hω with hω | hω
  · exact ⟨true, Finset.mem_univ _, by simpa using hω⟩
  · exact ⟨false, Finset.mem_univ _, by simpa using hω⟩

/-! ### Stationarity and coalescence -/

/-- **C1 (stationarity).** For every time `t ≤ T` the configuration `s_t` of the global chain has
law `μ_Λ`: the expectation of any observable of `s_t` is its Gibbs expectation (coupling `β`, zero
field, free boundary). -/
theorem ottDyn_global_stationary (β q : ℝ) (Λ : Finset Site) (l S T : ℕ) {t : ℕ} (ht : t ≤ T)
    (A : Finset Site → ℝ) :
    ottProb_mean β q Λ l S T (fun ω ↦ A (ottDyn_global Λ l S (ottProb_noise Λ l S T ω) t)) =
      gibbs Λ (fun _ ↦ β) 0 A := by
  induction t generalizing A with
  | zero =>
    have h := ottDyn_mean_coord β q (Sum.inl () : ottProb_idx Λ l S T)
      fun a : ↥Λ.powerset ↦ A a.1
    refine h.trans ?_
    change ∑ a : ↥Λ.powerset,
      boltzmann Λ (fun _ ↦ β) 0 a.1 / partitionFn Λ (fun _ ↦ β) 0 * A a.1 = _
    rw [Finset.sum_coe_sort Λ.powerset fun S' ↦
      boltzmann Λ (fun _ ↦ β) 0 S' / partitionFn Λ (fun _ ↦ β) 0 * A S', gibbs, Finset.sum_div]
    exact Finset.sum_congr rfl fun S' _ ↦ by ring
  | succ t ih =>
    have hdiag := ottDyn_mean_diag β q
      (Finset.univ.filter fun i : ottProb_idx Λ l S T ↦ ottDyn_idxTime i = t + 1)
      (fun ω ω' ↦ A (ottDyn_step Λ Λ l S ((ottProb_noise Λ l S T ω).coin (t + 1))
        ((ottProb_noise Λ l S T ω).code (t + 1))
        (ottDyn_global Λ l S (ottProb_noise Λ l S T ω') t)))
      (fun ω₁ ω₂ ω' h ↦ by
        rw [ottDyn_noise_coin_congr Λ l S T fun c hc ↦
            h _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩),
          ottDyn_noise_code_congr_time Λ l S T fun c hc ↦
            h _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)])
      fun ω ω₁ ω₂ h ↦ by
        rw [ottDyn_global_congr Λ l S T t fun i hi ↦ h i fun hmem ↦ by
          have := (Finset.mem_filter.1 hmem).2
          omega]
    simp only [ottDyn_global_succ]
    rw [hdiag]
    simp only [fun ω : ottProb_space Λ l S T ↦ ih (by omega) fun τ ↦
      A (ottDyn_step Λ Λ l S ((ottProb_noise Λ l S T ω).coin (t + 1))
        ((ottProb_noise Λ l S T ω).code (t + 1)) τ)]
    exact ottDyn_mean_gibbs_step β q Λ l S T ⟨by omega, ht⟩ A

/-- **C4 (coalescence).** Let `w` be a centre, `1 ≤ t ≤ T`, and let `σ`, `σ'` agree outside the
updated set `Q = R ∩ B_l(w)`. Then the block updates of `σ` and `σ'` with the codes `(t, w, ·, ·)`
differ with probability at most `ε_S`: a sweep whose codes on `Q` are all `0` makes every spin of
`Q` plus. -/
theorem ottDyn_blockUpdate_coalesce {β : ℝ} (hβ : 0 ≤ β) (q : ℝ) {Λ R : Finset Site}
    (hR : R ⊆ Λ) (l S T : ℕ) {t : ℕ} (ht : 1 ≤ t ∧ t ≤ T) {w : Site}
    (hw : w ∈ ottDyn_centres Λ l) {σ σ' : Finset Site}
    (hσ : ∀ x, x ∉ R ∩ ottBlock_ball w l → (x ∈ σ ↔ x ∈ σ')) :
    ottProb_prob β q Λ l S T (fun ω ↦
        ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w σ ≠
          ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w σ') ≤
      ottConst_epsS β l S := by
  classical
  -- the event does not read the coins: take `q = 0`
  have hq : ottProb_prob β q Λ l S T (fun ω ↦
      ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w σ ≠
        ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w σ') =
      ottProb_prob β 0 Λ l S T (fun ω ↦
      ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w σ ≠
        ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w σ') := by
    refine ottDyn_mean_congr_q β q 0 _ fun ω ω' h ↦ ?_
    have hc : (ottProb_noise Λ l S T ω).code t = (ottProb_noise Λ l S T ω').code t :=
      ottDyn_noise_code_congr_time Λ l S T fun c _ ↦ h _ fun c' ↦ by simp
    beta_reduce
    rw [hc]
  rw [hq, ottProb_prob_eq_mean]
  -- the sites of the block as elements of `Λ`
  set Qs : Finset ↥Λ := (R ∩ ottBlock_ball w l).subtype (· ∈ Λ) with hQs
  have hcard : Qs.card ≤ ottConst_b l := by
    rw [hQs, Finset.card_subtype, ottConst_b, ← ottBlock_card_ball w l]
    exact Finset.card_le_card ((Finset.filter_subset _ _).trans Finset.inter_subset_right)
  have hle : ∀ ω : ottProb_space Λ l S T,
      (if ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w σ ≠
        ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w σ' then (1 : ℝ)
        else 0) ≤ ∏ s : Fin S, (1 - ∏ x ∈ Qs,
          if ottDyn_codeAt ω (⟨t - 1, by omega⟩, ⟨w, hw⟩, s, x) = 0 then (1 : ℝ) else 0) := by
    intro ω
    simp only [Finset.prod_ite_zero, Finset.prod_const_one]
    split_ifs with hD
    · refine le_of_eq (Finset.prod_eq_one fun s _ ↦ ?_).symm
      have hns : ¬∀ x ∈ Qs, ottDyn_codeAt ω (⟨t - 1, by omega⟩, ⟨w, hw⟩, s, x) = 0 := by
        intro hall
        refine hD (ottDyn_blockUpdate_eq_of_zero Λ R l S _ w hσ ⟨s.val, s.isLt, fun x hx ↦ ?_⟩)
        have hxΛ : x ∈ Λ := hR (Finset.mem_inter.1 hx).1
        rw [ottDyn_noise_code_eq_codeAt Λ l S T ω ht hw s hxΛ]
        exact hall ⟨x, hxΛ⟩ (Finset.mem_subtype.2 hx)
      simp only [hns, ↓reduceIte, sub_zero]
    · exact Finset.prod_nonneg fun s _ ↦ by split_ifs <;> norm_num
  refine (ottProb_mean_mono hβ le_rfl zero_le_one hle).trans ?_
  rw [ottDyn_mean_prod_one_sub, ottConst_epsS]
  have hδ := ottConst_thr_mem β (-6)
  have h1 : ottConst_delta β ^ ottConst_b l ≤ ottConst_delta β ^ Qs.card :=
    pow_le_pow_of_le_one hδ.1 hδ.2 hcard
  have h2 : ottConst_delta β ^ Qs.card ≤ 1 := pow_le_one₀ hδ.1 hδ.2
  exact pow_le_pow_left₀ (by linarith) (by linarith) S

/-- **C4 (closeness to the block measure).** Let `1 ≤ t ≤ T`, `Q = R ∩ B_l(w)` and `x ∈ Q`. The
mean of the spin at `x` after the block update of `σ` with the codes `(t, w, ·, ·)` is within
`2 ε_S` of its mean under the block conditional measure `μ^σ_Q` (the heat-bath updates of `Q`
preserve `μ^σ_Q`; compare with a start distributed according to `μ^σ_Q`). -/
theorem ottDyn_blockUpdate_mean_sub_le {β : ℝ} (hβ : 0 ≤ β) (q : ℝ) {Λ R : Finset Site}
    (hR : R ⊆ Λ) (l S T : ℕ) {t : ℕ} (ht : 1 ≤ t ∧ t ≤ T) {w : Site} (σ : Finset Site)
    {x : Site} (hx : x ∈ R ∩ ottBlock_ball w l) :
    |ottProb_mean β q Λ l S T (fun ω ↦
        spin (ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w σ) x) -
      ottBlock_gibbs β Λ (R ∩ ottBlock_ball w l) σ (fun S' ↦ spin S' x)| ≤
      2 * ottConst_epsS β l S := by
  classical
  have hQΛ : R ∩ ottBlock_ball w l ⊆ Λ := Finset.inter_subset_left.trans hR
  have hw : w ∈ ottDyn_centres Λ l := ottDyn_mem_centres.2
    ⟨x, hQΛ hx, ottBlock_mem_ball_comm.1 (Finset.mem_inter.1 hx).2⟩
  -- the mean of the spin at `x` after the block update of `τ`, for `q = 0`
  have hcongr : ∀ τ : Finset Site, ottProb_mean β q Λ l S T (fun ω ↦
      spin (ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w τ) x) =
      ottProb_mean β 0 Λ l S T (fun ω ↦
      spin (ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w τ) x) := by
    intro τ
    refine ottDyn_mean_congr_q β q 0 _ fun ω ω' h ↦ ?_
    have hc : (ottProb_noise Λ l S T ω).code t = (ottProb_noise Λ l S T ω').code t :=
      ottDyn_noise_code_congr_time Λ l S T fun c _ ↦ h _ fun c' ↦ by simp
    rw [hc]
  -- the block measure is invariant under the block update
  have hinv : ottBlock_gibbs β Λ (R ∩ ottBlock_ball w l) σ (fun S' ↦ spin S' x) =
      ottDyn_law β Λ (R ∩ ottBlock_ball w l) σ fun τ ↦ ottProb_mean β 0 Λ l S T fun ω ↦
        spin (ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w τ) x := by
    rw [ottDyn_law_mean, ottDyn_mean_blockUpdate β 0 hQΛ R l S T ht hw (Finset.Subset.refl _)
      (ottDyn_law β Λ (R ∩ ottBlock_ball w l) σ)
      (fun y hy A ↦ ottDyn_law_update β hQΛ σ hy A) fun τ ↦ spin τ x]
    refine siteField_gibbs_obs_congr _ _ _ fun S' _ ↦ ?_
    simp only [spin, Finset.mem_union, Finset.mem_sdiff, hx, not_true_eq_false, and_false,
      false_or]
  -- two starts that agree outside the block have close means
  have hclose : ∀ S' : Finset Site, S' ⊆ R ∩ ottBlock_ball w l →
      |ottProb_mean β 0 Λ l S T (fun ω ↦
        spin (ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w σ) x) -
      ottProb_mean β 0 Λ l S T (fun ω ↦ spin (ottDyn_blockUpdate Λ R l S
        ((ottProb_noise Λ l S T ω).code t w) w ((σ \ (R ∩ ottBlock_ball w l)) ∪ S')) x)| ≤
      2 * ottConst_epsS β l S := by
    intro S' hS'
    have hσ : ∀ y, y ∉ R ∩ ottBlock_ball w l →
        (y ∈ σ ↔ y ∈ (σ \ (R ∩ ottBlock_ball w l)) ∪ S') := fun y hy ↦ by
      have hyS : y ∉ S' := fun h ↦ hy (hS' h)
      simp only [Finset.mem_union, Finset.mem_sdiff, hy, not_false_eq_true, and_true, hyS,
        or_false]
    have hco := ottDyn_blockUpdate_coalesce hβ 0 hR l S T ht hw hσ
    have hpt : ∀ a b : Finset Site, spin a x - spin b x ≤ 2 * if a ≠ b then (1 : ℝ) else 0 := by
      intro a b
      split_ifs with hab
      · have h1 := abs_le.1 (siteField_abs_spin_le a x)
        have h2 := abs_le.1 (siteField_abs_spin_le b x)
        linarith
      · rw [not_not.1 hab]
        simp
    rw [← ottDyn_mean_sub, abs_le]
    constructor
    · have h1 := ottProb_mean_mono hβ le_rfl zero_le_one (Λ := Λ) (l := l) (S := S) (T := T)
        fun ω ↦ hpt (ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w
          ((σ \ (R ∩ ottBlock_ball w l)) ∪ S'))
          (ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w σ)
      rw [ottDyn_mean_sub] at h1 ⊢
      rw [ottProb_mean_const_mul_indicator] at h1
      have h2 : ottProb_prob β 0 Λ l S T (fun ω ↦
          ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w
            ((σ \ (R ∩ ottBlock_ball w l)) ∪ S') ≠
          ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w σ) =
          ottProb_prob β 0 Λ l S T (fun ω ↦
          ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w σ ≠
          ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w
            ((σ \ (R ∩ ottBlock_ball w l)) ∪ S')) := by
        congr 1
        funext ω
        exact propext ne_comm
      linarith
    · have h1 := ottProb_mean_mono hβ le_rfl zero_le_one (Λ := Λ) (l := l) (S := S) (T := T)
        fun ω ↦ hpt (ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w σ)
          (ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w
            ((σ \ (R ∩ ottBlock_ball w l)) ∪ S'))
      rw [ottProb_mean_const_mul_indicator] at h1
      linarith
  rw [hcongr σ, hinv]
  have hup := siteField_gibbs_mono (R ∩ ottBlock_ball w l) (siteField_latticeCoupling β)
    (ottBlock_field β Λ (R ∩ ottBlock_ball w l) σ)
    (A := fun S' ↦ ottProb_mean β 0 Λ l S T fun ω ↦ spin (ottDyn_blockUpdate Λ R l S
      ((ottProb_noise Λ l S T ω).code t w) w ((σ \ (R ∩ ottBlock_ball w l)) ∪ S')) x)
    (B := fun _ ↦ ottProb_mean β 0 Λ l S T (fun ω ↦
      spin (ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w σ) x) +
        2 * ottConst_epsS β l S)
    fun S' hS' ↦ by linarith [(abs_le.1 (hclose S' hS')).1]
  have hlo := siteField_gibbs_mono (R ∩ ottBlock_ball w l) (siteField_latticeCoupling β)
    (ottBlock_field β Λ (R ∩ ottBlock_ball w l) σ)
    (A := fun _ ↦ ottProb_mean β 0 Λ l S T (fun ω ↦
      spin (ottDyn_blockUpdate Λ R l S ((ottProb_noise Λ l S T ω).code t w) w σ) x) -
        2 * ottConst_epsS β l S)
    (B := fun S' ↦ ottProb_mean β 0 Λ l S T fun ω ↦ spin (ottDyn_blockUpdate Λ R l S
      ((ottProb_noise Λ l S T ω).code t w) w ((σ \ (R ∩ ottBlock_ball w l)) ∪ S')) x)
    fun S' hS' ↦ by linarith [(abs_le.1 (hclose S' hS')).2]
  rw [siteField_gibbs_const] at hup hlo
  rw [abs_le]
  constructor
  · have := hup
    unfold ottDyn_law ottBlock_gibbs
    linarith
  · unfold ottDyn_law ottBlock_gibbs
    linarith

end Ising3D
