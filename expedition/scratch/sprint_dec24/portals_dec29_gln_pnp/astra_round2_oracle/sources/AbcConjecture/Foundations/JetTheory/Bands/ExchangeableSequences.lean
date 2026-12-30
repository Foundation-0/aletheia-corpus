module

public import AbcConjecture.Foundations.JetTheory.Bands.GroupActions

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
open HCone Hadamard

section Cone
variable {X Y : Type*} [MetricSpace X] [HCone X] [Hadamard X] [MetricSpace Y] [HCone Y] [Hadamard Y]
def IsExchangeableSeq (x : ℕ → X) : Prop :=
  ∀ i j, ∃ f : X → X, Isometry f ∧ (∀ (c : ℝ≥0) y, f (c • y) = c • f y) ∧ ∀ n, f (x n) = x (Equiv.swap i j n)
def tb (x : ℕ → X) : X := haveI : Nonempty X := ⟨0⟩; limUnder atTop (indMean x)
def iteratedBox (x : ℕ → X) : ℕ → X
  | 0 => 0
  | n + 1 => iteratedBox x n ⊞₂ x n
theorem iteratedBox_eq_boxSum (x : ℕ → X) (n : ℕ) : iteratedBox x n = boxSum x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iteratedBox, boxSum, ih]
theorem iteratedBox_succ_eq (x : ℕ → X) (n : ℕ) : iteratedBox x (n + 1) = ((n : ℝ≥0) + 1) • indMean x n := by
  rw [indMean_eq, iteratedBox_eq_boxSum, smul_smul, mul_inv_cancel₀ (by positivity), one_smul]
theorem sum_inner_le_inner_iteratedBox (x : ℕ → X) (n : ℕ) (ξ : X) : ∑ i ∈ Finset.range n, ip (x i) ξ ≤ ip (iteratedBox x n) ξ := by
  simpa only [iteratedBox_eq_boxSum, coneInner_comm ξ] using sum_ip_le_ip_boxSum₂ ξ x n
variable {x : ℕ → X}

private structure IsCentre (x : ℕ → X) (p : X) : Prop where
  dist_eq : ∀ i, dist p (x i) = dist p (x 0)
  var : ∀ y r, (∀ᶠ i in atTop, dist y (x i) ≤ r) → dist y p ^ 2 + dist p (x 0) ^ 2 ≤ r ^ 2

omit [Hadamard X] in
private theorem map_zero_of_smul {f : X → X} (hs : ∀ (c : ℝ≥0) y, f (c • y) = c • f y) : f 0 = 0 := by
  simpa using hs 0 0

omit [Hadamard X] in
theorem IsExchangeableSeq.nrm_eq (h : IsExchangeableSeq x) (i : ℕ) : nrm (x i) = nrm (x 0) := by
  obtain ⟨f, hf, hs, hx⟩ := h 0 i
  rw [nrm, nrm, ← hf.dist_eq (x 0), hx, map_zero_of_smul hs, Equiv.swap_apply_left]

omit [HCone X] [Hadamard X] in
private theorem dist_eq_of_fixed {f : X → X} (hf : Isometry f) {i j : ℕ} (hx : ∀ n, f (x n) = x (Equiv.swap i j n))
    {y : X} (hy : f y = y) : dist y (x i) = dist y (x j) := by
  rw [← hf.dist_eq y, hy, hx, Equiv.swap_apply_left]

private def bar (x : ℕ → X) (n : ℕ) : X :=
  haveI : Nonempty X := ⟨0⟩; bary (Finset.range (n + 1)) (fun _ => 1 / ((n : ℝ) + 1)) x

private theorem sum_weights (n : ℕ) : ∑ _i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) = 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_succ, mul_one_div_cancel (by positivity)]

private theorem IsExchangeableSeq.dist_bar (h : IsExchangeableSeq x) {n i : ℕ} (hi : i ≤ n) :
    dist (bar x n) (x i) = dist (bar x n) (x 0) := by
  have : Nonempty X := ⟨0⟩
  obtain ⟨f, hf, -, hx⟩ := h i 0
  refine dist_eq_of_fixed hf hx ?_
  have pos : ∀ k ∈ Finset.range (n + 1), 0 ≤ 1 / ((n : ℝ) + 1) := fun _ _ => by positivity
  rw [bar, map_bary _ _ _ pos (sum_weights n) hf]
  simp only [hx]
  refine bary_equiv _ _ _ pos (sum_weights n) _ (Equiv.swap i 0) fun k => ?_
  rw [Equiv.swap_apply_def]
  split_ifs <;> simp only [Finset.mem_range] <;> omega

private theorem IsExchangeableSeq.bar_var (h : IsExchangeableSeq x) (n : ℕ) (y : X) : dist y (bar x n) ^ 2 + dist (bar x n) (x 0) ^ 2 ≤
    1 / ((n : ℝ) + 1) * ∑ i ∈ Finset.range (n + 1), dist y (x i) ^ 2 := by
  have : Nonempty X := ⟨0⟩
  have var : dist y (bar x n) ^ 2 + ∑ i ∈ Finset.range (n + 1), 1 / ((n : ℝ) + 1) * dist (bar x n) (x i) ^ 2 ≤ _ :=
    bary_spec _ _ x (fun _ _ => by positivity) (sum_weights n) y
  rw [Finset.sum_congr rfl fun i hi => by rw [h.dist_bar (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))],
    ← Finset.sum_mul, sum_weights, one_mul, ← Finset.mul_sum] at var
  exact var

private theorem IsExchangeableSeq.bar_var_const (h : IsExchangeableSeq x) (n : ℕ) {y : X} {r : ℝ} (hy : ∀ i ≤ n, dist y (x i) = r) :
    dist y (bar x n) ^ 2 + dist (bar x n) (x 0) ^ 2 ≤ r ^ 2 := by
  have var := h.bar_var n y
  rwa [Finset.sum_congr rfl fun i hi => by rw [hy i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))], Finset.mul_sum,
    ← Finset.sum_mul, sum_weights, one_mul] at var

private theorem IsExchangeableSeq.cauchySeq_bar (h : IsExchangeableSeq x) : CauchySeq (bar x) := by
  have step : ∀ {n m}, n ≤ m →
      dist (bar x m) (bar x n) ^ 2 + dist (bar x n) (x 0) ^ 2 ≤ dist (bar x m) (x 0) ^ 2 :=
    fun hnm => h.bar_var_const _ fun i hi => h.dist_bar (hi.trans hnm)
  have mono : Monotone fun n => dist (bar x n) (x 0) ^ 2 := fun n m hnm => by
    linarith [step hnm, sq_nonneg (dist (bar x m) (bar x n))]
  have bdd : BddAbove (Set.range fun n => dist (bar x n) (x 0) ^ 2) := by
    refine ⟨nrm (x 0) ^ 2, Set.forall_mem_range.2 fun n => ?_⟩
    have := h.bar_var_const n (y := 0) fun i _ => (dist_comm _ _).trans (h.nrm_eq i)
    linarith [sq_nonneg (dist 0 (bar x n))]
  have cauchy := (tendsto_atTop_ciSup mono bdd).cauchySeq
  rw [Metric.cauchySeq_iff'] at cauchy ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := cauchy (ε ^ 2) (by positivity)
  refine ⟨N, fun n hn => lt_of_pow_lt_pow_left₀ 2 hε.le ?_⟩
  linarith [step hn, (abs_lt.1 (hN n hn)).2]

private theorem IsExchangeableSeq.exists_centre (h : IsExchangeableSeq x) : ∃ p, IsCentre x p := by
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete h.cauchySeq_bar
  refine ⟨p, fun i => ?_, fun y r hy => ?_⟩
  · refine tendsto_nhds_unique_of_eventuallyEq (hp.dist tendsto_const_nhds) (hp.dist tendsto_const_nhds) ?_
    filter_upwards [eventually_ge_atTop i] with n hn using h.dist_bar hn
  · have excess : Tendsto (fun i => max (dist y (x i) ^ 2) (r ^ 2)) atTop (𝓝 (r ^ 2)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hy] with i hi using (max_eq_right (pow_le_pow_left₀ dist_nonneg hi 2)).symm
    refine le_of_tendsto_of_tendsto' (((tendsto_const_nhds.dist hp).pow 2).add ((hp.dist tendsto_const_nhds).pow 2))
      (excess.cesaro.comp (tendsto_add_atTop_nat 1)) fun n => (h.bar_var n y).trans ?_
    rw [Function.comp_apply, Nat.cast_succ, one_div]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => le_max_left _ _) (by positivity)

omit [HCone X] [Hadamard X] in
private theorem IsCentre.eq_of_dist_le {p y : X} (hp : IsCentre x p)
    (hy : ∀ᶠ i in atTop, dist y (x i) ≤ dist p (x 0)) : y = p := by
  have := hp.var y _ hy
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

omit [HCone X] [Hadamard X] in
private theorem IsCentre.fixed {p : X} (hp : IsCentre x p) {f : X → X} (hf : Isometry f)
    (hx : ∀ᶠ i in atTop, f (x i) = x i) : f p = p := by
  refine hp.eq_of_dist_le ?_
  filter_upwards [hx] with i hi
  rw [← hi, hf.dist_eq, hp.dist_eq]

private theorem eventually_swap (i j : ℕ) : ∀ᶠ n in atTop, Equiv.swap i j n = n := by
  filter_upwards [eventually_gt_atTop i, eventually_gt_atTop j] with n hi hj
  exact Equiv.swap_apply_of_ne_of_ne hi.ne' hj.ne'

omit [Hadamard X] in
private theorem IsCentre.var_fixed {p y : X} (hp : IsCentre x p) (h : IsExchangeableSeq x) {i : ℕ}
    (hy : ∀ᶠ j in atTop, ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) →
      (∀ n, f (x n) = x (Equiv.swap j i n)) → f y = y) :
    dist y p ^ 2 + dist p (x i) ^ 2 ≤ dist y (x i) ^ 2 := by
  rw [hp.dist_eq i]
  refine hp.var y _ (hy.mono fun j hj => ?_)
  obtain ⟨f, hf, hs, hx⟩ := h j i
  exact (dist_eq_of_fixed hf hx (hj f hf hs hx)).le

private theorem IsCentre.dist_indMean {p : X} (hp : IsCentre x p) (h : IsExchangeableSeq x) (n : ℕ) :
    dist (indMean x n) p ^ 2 ≤ dist p (x 0) ^ 2 / (n + 1) := by
  refine indMean_sq_le n (fun i _ => ((dist_comm _ _).trans (hp.dist_eq i)).le) fun i _ => hp.var_fixed h ?_
  filter_upwards [eventually_gt_atTop i] with j hj f hf _ hx
  refine eq_of_dist_eq_zero (le_antisymm ?_ dist_nonneg)
  rw [map_indMean hf]
  refine dist_indMean_le i fun k hk => ?_
  rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), dist_self]

private theorem IsCentre.tendsto {p : X} (hp : IsCentre x p) (h : IsExchangeableSeq x) : Tendsto (indMean x) atTop (𝓝 p) := by
  have rate : Tendsto (fun n : ℕ => √(dist p (x 0) ^ 2 / (n + 1))) atTop (𝓝 0) := by
    simpa only [mul_one_div, mul_zero, Real.sqrt_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (dist p (x 0) ^ 2)).sqrt
  exact tendsto_iff_dist_tendsto_zero.2
    (squeeze_zero (fun _ => dist_nonneg) (fun n => Real.le_sqrt_of_sq_le (hp.dist_indMean h n)) rate)

private theorem IsExchangeableSeq.isCentre (h : IsExchangeableSeq x) : IsCentre x (tb x) := by
  obtain ⟨p, hp⟩ := h.exists_centre
  rwa [tb, (hp.tendsto h).limUnder_eq]

theorem IsExchangeableSeq.dist_indMean (h : IsExchangeableSeq x) (n : ℕ) :
    dist (indMean x n) (tb x) ^ 2 ≤ dist (x 0) (tb x) ^ 2 / (n + 1) := by
  rw [dist_comm (x 0)]
  exact h.isCentre.dist_indMean h n
theorem IsExchangeableSeq.tendsto (h : IsExchangeableSeq x) : Tendsto (indMean x) atTop (𝓝 (tb x)) := h.isCentre.tendsto h
theorem IsExchangeableSeq.isometry_fixes_tailBarycenter (h : IsExchangeableSeq x) {f : X → X} (hf : Isometry f) (hx : ∀ᶠ i in atTop, f (x i) = x i) :
    f (tb x) = tb x := h.isCentre.fixed hf hx
theorem IsExchangeableSeq.tailBarycenter_swap (h : IsExchangeableSeq x) {f : X → X} (hf : Isometry f) {i j : ℕ}
    (hx : ∀ n, f (x n) = x (Equiv.swap i j n)) : f (tb x) = tb x :=
  h.isometry_fixes_tailBarycenter hf ((eventually_swap i j).mono fun n hn => by rw [hx, hn])
theorem IsExchangeableSeq.inner_tailBarycenter (h : IsExchangeableSeq x) (i : ℕ) : ip (x i) (tb x) = nrm (tb x) ^ 2 := by
  have ray : ∀ t : ℝ≥0, dist (t • tb x) (tb x) ^ 2 + dist (tb x) (x i) ^ 2 ≤ dist (t • tb x) (x i) ^ 2 := fun t =>
    h.isCentre.var_fixed h (.of_forall fun j f hf hs hx => by rw [hs, h.tailBarycenter_swap hf hx])
  have h₀ := ray 0
  have h₂ := ray 2
  simp only [dist_sq_eq, nrm_smul, coneInner_smul_left, coneInner_self, coneInner_comm (tb x), NNReal.coe_zero, NNReal.coe_ofNat] at h₀ h₂
  linarith
theorem IsExchangeableSeq.dist_tailBarycenter_sq (h : IsExchangeableSeq x) (i : ℕ) : dist (x i) (tb x) ^ 2 = nrm (x 0) ^ 2 - nrm (tb x) ^ 2 := by
  rw [dist_sq_eq, h.inner_tailBarycenter, h.nrm_eq]; ring
theorem IsExchangeableSeq.norm_tailBarycenter_le (h : IsExchangeableSeq x) : nrm (tb x) ≤ nrm (x 0) :=
  le_of_sq_le_sq (by linarith [h.dist_tailBarycenter_sq 0, sq_nonneg (dist (x 0) (tb x))]) (nrm_nonneg _)
theorem IsExchangeableSeq.tailBarycenter_mem (h : IsExchangeableSeq x) {C : Set X} (hC : IsClosedConvexNonempty C) (hx : ∀ᶠ i in atTop, x i ∈ C) : tb x ∈ C := by
  have : proj C (tb x) = tb x := by
    refine h.isCentre.eq_of_dist_le (hx.mono fun i hi => ?_)
    have := (proj_lip hC).dist_le_mul (tb x) (x i)
    rwa [proj_eq_self hC hi, NNReal.coe_one, one_mul, h.isCentre.dist_eq] at this
  exact this ▸ proj_mem hC _
theorem closedConvex_setOf_le_inner {ξ : X} {t : ℝ} (ne : ∃ z, t ≤ ip z ξ) : IsClosedConvexNonempty {z | t ≤ ip z ξ} := by
  refine ⟨isClosed_le continuous_const (continuous_coneInner.comp (Continuous.prodMk_left ξ)), fun y hy z hz s hs => ?_, ne⟩
  have := gconcave_inner ξ y z s hs
  simp only [Set.mem_ofPred_eq, coneInner_comm _ ξ] at hy hz ⊢
  nlinarith [hs.1, hs.2]
theorem IsExchangeableSeq.le_inner_tailBarycenter (h : IsExchangeableSeq x) {ξ : X} {t : ℝ} (ht : ∀ᶠ i in atTop, t ≤ ip (x i) ξ) : t ≤ ip (tb x) ξ :=
  h.tailBarycenter_mem (closedConvex_setOf_le_inner (ht.exists.elim fun i hi => ⟨x i, hi⟩)) ht
theorem IsExchangeableSeq.tailBarycenter_comp_embedding (h : IsExchangeableSeq x) (ι : ℕ ↪ ℕ) : IsExchangeableSeq (x ∘ ι) ∧ tb (x ∘ ι) = tb x := by
  have h' : IsExchangeableSeq (x ∘ ι) := fun i j => (h (ι i) (ι j)).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by rw [Function.comp_apply, hx, ι.injective.swap_apply, Function.comp_apply]⟩
  have const : ∀ i, dist (tb (x ∘ ι)) (x i) = dist (tb (x ∘ ι)) (x (ι 0)) := fun i => by
    obtain ⟨f, hf, -, hx⟩ := h i (ι 0)
    refine dist_eq_of_fixed hf hx (h'.isometry_fixes_tailBarycenter hf ?_)
    filter_upwards [ι.injective.nat_tendsto_atTop.eventually (eventually_swap i (ι 0))] with n hn
    rw [Function.comp_apply, hx, hn]
  refine ⟨h', h.isCentre.eq_of_dist_le (.of_forall fun i => ?_)⟩
  have := h'.isCentre.var (tb x) _ (.of_forall fun k => (h.isCentre.dist_eq (ι k)).le)
  rw [const]
  exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) this) dist_nonneg
theorem IsExchangeableSeq.map_tailBarycenter (h : IsExchangeableSeq x) {f : X → Y} (hf : Isometry f) : f (tb x) = tb (f ∘ x) := by
  have lim : Tendsto (indMean (f ∘ x)) atTop (𝓝 (f (tb x))) :=
    ((hf.continuous.tendsto _).comp h.tendsto).congr fun n => map_indMean hf x n
  exact lim.limUnder_eq.symm
theorem nonpos_of_norm_partialSum_sq_le {ξ : X} {C t : ℝ} (h : ∀ n, nrm (iteratedBox x n) ^ 2 ≤ C * n) (ht : ∀ i, t ≤ ip (x i) ξ) :
    t ≤ 0 := by
  refine le_of_not_gt fun pos => ?_
  obtain ⟨n, hn⟩ := exists_nat_gt (max (C * nrm ξ ^ 2 / t ^ 2) 0)
  have n0 : (0 : ℝ) < n := (le_max_right _ _).trans_lt hn
  have big : C * nrm ξ ^ 2 < n * t ^ 2 := (div_lt_iff₀ (by positivity)).1 ((le_max_left _ _).trans_lt hn)
  have low : n * t ≤ nrm (iteratedBox x n) * nrm ξ := by
    have := Finset.card_nsmul_le_sum (Finset.range n) _ t fun i _ => ht i
    rw [Finset.card_range, nsmul_eq_mul] at this
    exact this.trans ((sum_inner_le_inner_iteratedBox x n ξ).trans ((le_abs_self _).trans (abs_coneInner_le _ _)))
  have sq := pow_le_pow_left₀ (by positivity) low 2
  have := mul_le_mul_of_nonneg_right (h n) (sq_nonneg (nrm ξ))
  nlinarith [mul_lt_mul_of_pos_left big n0]

private theorem IsExchangeableSeq.ray_box (h : IsExchangeableSeq x) (r : ℝ≥0) :
    IsExchangeableSeq (fun i => r • tb x ⊞₂ x i) ∧ tb (fun i => r • tb x ⊞₂ x i) = (r + 1) • tb x := by
  have h' : IsExchangeableSeq fun i => r • tb x ⊞₂ x i := fun i j => (h i j).imp fun f ⟨hf, hs, hx⟩ =>
    ⟨hf, hs, fun n => by rw [map_box hf.lipschitzWith hs (hf.dist_eq _ _), hs, h.tailBarycenter_swap hf hx, hx]⟩
  refine ⟨h', ?_⟩
  obtain ⟨q, hq⟩ : ∃ q, q = tb fun i => r • tb x ⊞₂ x i := ⟨_, rfl⟩
  have split : ∀ y : X, (r + 1) • y = r • y ⊞₂ y := fun y => by rw [← smul_box_smul, one_smul]
  have near : ∀ i, dist q (r • tb x ⊞₂ x i) ≤ dist (tb x) (x 0) := fun i => by
    have := h'.isCentre.var ((r + 1) • tb x) (dist (tb x) (x 0)) (.of_forall fun k => by
      simpa only [split, dist_self, zero_add, h.isCentre.dist_eq k] using dist_box (r • tb x) (tb x) (r • tb x) (x k))
    rw [← h'.isCentre.dist_eq i, ← hq] at this
    exact le_of_sq_le_sq (le_trans (le_add_of_nonneg_left (sq_nonneg _)) this) dist_nonneg
  have ne : r + 1 ≠ 0 := by positivity
  have back : (r + 1)⁻¹ • q = tb x := by
    refine h.isCentre.eq_of_dist_le (.of_forall fun i => ?_)
    refine le_of_mul_le_mul_left (a := ((r + 1 : ℝ≥0) : ℝ)) ?_ (by positivity)
    have h₁ := dist_box (r • tb x) (x i) (r • x i) (x i)
    rw [dist_self, HCone.dist_smul, h.isCentre.dist_eq i, ← split] at h₁
    have h₂ := dist_triangle q (r • tb x ⊞₂ x i) ((r + 1) • x i)
    rw [← HCone.dist_smul, smul_inv_smul₀ ne]
    push_cast
    linarith [near i]
  rw [← hq, ← back, smul_inv_smul₀ ne]

private theorem inner_smul_box (b y : X) (r : ℝ≥0) : ip b (r • b ⊞₂ y) = r * nrm b ^ 2 + ip b y := by
  obtain rfl | ne := eq_or_ne r 0
  · simp
  have e : ip (r • b) (r • b ⊞₂ y) = nrm (r • b) ^ 2 + ip (r • b) y := by
    rw [ip, nrm_box_sq, dist_box_self]; ring
  rw [coneInner_smul_left, coneInner_smul_left, nrm_smul] at e
  exact mul_left_cancel₀ (NNReal.coe_ne_zero.2 ne) (by linarith)

private theorem IsExchangeableSeq.le_dist_ray (h : IsExchangeableSeq x) {n : ℕ} {y : X}
    (hy : ∀ᶠ j in atTop, ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) →
      (∀ k, f (x k) = x (Equiv.swap j n k)) → f y = y) (r : ℝ≥0) :
    nrm (x n) ^ 2 + nrm y ^ 2 - 2 * ip y (tb x) ≤ dist (r • tb x ⊞₂ x n) (r • tb x ⊞₂ y) ^ 2 := by
  obtain ⟨h', e⟩ := h.ray_box r
  have le : ip (r • tb x ⊞₂ x n) (r • tb x ⊞₂ y) ≤ ip ((r + 1) • tb x) (r • tb x ⊞₂ y) := by
    refine e ▸ h'.le_inner_tailBarycenter (hy.mono fun j hj => ?_)
    obtain ⟨f, hf, hs, hx⟩ := h j n
    have box : ∀ z, f (r • tb x ⊞₂ z) = r • tb x ⊞₂ f z := fun z => by
      rw [map_box hf.lipschitzWith hs (hf.dist_eq _ _), hs, h.tailBarycenter_swap hf hx]
    rw [← map_coneInner hf (map_zero_of_smul hs) (r • tb x ⊞₂ x j), box, box, hj f hf hs hx, hx, Equiv.swap_apply_left]
  rw [coneInner_smul_left, inner_smul_box] at le
  rw [dist_sq_eq, nrm_box_sq, nrm_box_sq, coneInner_smul_left, coneInner_smul_left, nrm_smul, coneInner_comm _ (x n), h.inner_tailBarycenter, coneInner_comm y]
  push_cast at le
  linarith

omit [HCone X] [HCone Y] in
private theorem dist_map_mid_sq {c : X → Y} (hc : LipschitzWith 1 c) (u v : X) :
    dist (c (mid u v)) (mid (c u) (c v)) ^ 2 ≤ (dist u v ^ 2 - dist (c u) (c v) ^ 2) / 4 := by
  have half : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h₁ := hc.dist_le_mul (mid u v) u
  have h₂ := hc.dist_le_mul (mid u v) v
  rw [NNReal.coe_one, one_mul, dist_comm (mid u v), mid, dist_geo_left u v half] at h₁
  rw [NNReal.coe_one, one_mul, mid, dist_geo_right u v half] at h₂
  have h₃ := pow_le_pow_left₀ dist_nonneg h₁ 2
  have h₄ := pow_le_pow_left₀ dist_nonneg h₂ 2
  have := dist_midpoint_sq_le₂ (c u) (c v) (c (geo u v (1 / 2)))
  rw [mid] at ⊢
  linarith

section Par
variable {n n' y z : X} (o : n ⊞₂ n' = 0) (hy : Par n n' y) (hz : Par n n' z)
include o hy
private theorem par_box_ray (a : ℝ≥0) : Par n n' (y ⊞₂ a • n) := hy.box o ((par_self o).smul a)
private theorem ray_cancel (a t : ℝ≥0) : y ⊞₂ a • n ⊞₂ (a + t) • n' = y ⊞₂ t • n' := by
  have o' : n' ⊞₂ n = 0 := (box_comm _ _).trans o
  rw [← (Par.box_smul o' (par_box_ray o hy a).symm a t).1, Par.cancel (opp_smul o a) (hy.smul_left a)]
include hz
private theorem ray_box_ray (a t : ℝ≥0) : (y ⊞₂ a • n) ⊞₂ (z ⊞₂ t • n) = (y ⊞₂ z) ⊞₂ (a + t) • n := by
  rw [← Par.assoc (opp_smul o t) ((par_box_ray o hy a).smul_left t) (hz.smul_left t), box_comm _ z,
    ← Par.assoc (opp_smul o a) (hz.smul_left a) (hy.smul_left a), box_comm z, (Par.box_smul o (hy.box o hz) a t).1]
end Par

private structure IsTangent (c : X → Y) (b : X) (b' : Y) : Prop where
  lip : LipschitzWith 1 c
  smul : ∀ (a : ℝ≥0) y, c (a • y) = a • c y
  nrm_eq : ∀ y, nrm (c y) = nrm y
  opp : c b ⊞₂ b' = 0
  par : ∀ y, Par (c b) b' (c y)
  ip_eq : ∀ y, ip (c y) (c b) = ip y b
  dist_eq : ∀ y z, Tendsto (fun r : ℝ≥0 => dist (r • b ⊞₂ y) (r • b ⊞₂ z)) atTop (𝓝 (dist (c y) (c z)))

namespace IsTangent
variable {c : X → Y} {b : X} {b' : Y}
private theorem opp' (hc : IsTangent c b b') : b' ⊞₂ c b = 0 := (box_comm _ _).trans hc.opp
private theorem map_ray (hc : IsTangent c b b') (y : X) (r : ℝ≥0) : c (y ⊞₂ r • b) = c y ⊞₂ r • c b := by
  rw [map_box hc.lip hc.smul, hc.smul]
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_eq, hc.nrm_eq, hc.nrm_eq, hc.smul, coneInner_smul_right,
    coneInner_smul_right, hc.ip_eq]
private theorem tendsto_box (hc : IsTangent c b b') (y z : X) : Tendsto (fun r : ℝ≥0 =>
    dist (c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b))) ((c y ⊞₂ c z) ⊞₂ (r + r) • c b)) atTop (𝓝 0) := by
  have lim : Tendsto (fun r : ℝ≥0 => √(dist (r • b ⊞₂ y) (r • b ⊞₂ z) ^ 2 - dist (c y) (c z) ^ 2)) atTop (𝓝 0) := by
    have := (((hc.dist_eq y z).pow 2).sub_const (dist (c y) (c z) ^ 2)).sqrt
    rwa [_root_.sub_self, Real.sqrt_zero] at this
  refine squeeze_zero (fun _ => dist_nonneg) (fun r => Real.le_sqrt_of_sq_le ?_) lim
  have := dist_map_mid_sq hc.lip (y ⊞₂ r • b) (z ⊞₂ r • b)
  rw [hc.map_ray, hc.map_ray, Par.dist_box (opp_smul hc.opp r) ((hc.par y).smul_left r) ((hc.par z).smul_left r)]
    at this
  rw [← ray_box_ray hc.opp (hc.par y) (hc.par z), box_comm _ y, box_comm _ z]
  change dist (c ((2 : ℝ≥0) • mid _ _)) ((2 : ℝ≥0) • mid _ _) ^ 2 ≤ _
  rw [hc.smul, HCone.dist_smul, mul_pow, NNReal.coe_ofNat]
  linarith
private theorem box_mem_closure (hc : IsTangent c b b') {𝒦 : Set X} (hb : ∀ r : ℝ≥0, r • b ∈ 𝒦)
    (box : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦) {u v : Y}
    (hu : u ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'})
    (hv : v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'}) :
    u ⊞₂ v ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'} := by
  rw [← closure_closure]
  refine map_mem_closure₂ (f := HCone.box) continuous_box hu hv ?_
  rintro _ ⟨y, hy, s, rfl⟩ _ ⟨z, hz, t, rfl⟩
  have lim : Tendsto (fun r : ℝ≥0 => c ((y ⊞₂ r • b) ⊞₂ (z ⊞₂ r • b)) ⊞₂ (r + r + (s + t)) • b') atTop
      (𝓝 ((c y ⊞₂ s • b') ⊞₂ (c z ⊞₂ t • b'))) := by
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg) (fun r => ?_) (hc.tendsto_box y z))
    rw [ray_box_ray hc.opp' (hc.par y).symm (hc.par z).symm,
      ← ray_cancel hc.opp ((hc.par y).box hc.opp (hc.par z)) (r + r)]
    exact (dist_box _ _ _ _).trans_eq (by rw [dist_self, add_zero])
  exact mem_closure_of_tendsto lim
    (.of_forall fun r => ⟨_, box _ (box _ hy _ (hb r)) _ (box _ hz _ (hb r)), _, rfl⟩)
end IsTangent

private theorem IsExchangeableSeq.inner_partialSum_tangent_nonpos (h : IsExchangeableSeq x) {c : X → Y} {b' : Y} (hc : IsTangent c (tb x) b') (n : ℕ) :
    ip (iteratedBox (fun i => c (x i) ⊞₂ b') n) (c (x n) ⊞₂ b') ≤ 0 := by
  let 𝒦 : Set X := {y | ∀ f : X → X, Isometry f → (∀ (c : ℝ≥0) y, f (c • y) = c • f y) → f (tb x) = tb x →
    (∀ i < n, f (x i) = x i) → f y = y}
  have ray : ∀ r : ℝ≥0, r • tb x ∈ 𝒦 := fun r f _ hs hb _ => by rw [hs, hb]
  have box : ∀ y ∈ 𝒦, ∀ z ∈ 𝒦, y ⊞₂ z ∈ 𝒦 := fun y hy z hz f hf hs hb hx => by
    rw [map_box hf.lipschitzWith hs (hf.dist_eq _ _), hy f hf hs hb hx, hz f hf hs hb hx]
  have mem : ∀ m ≤ n, iteratedBox (fun i => c (x i) ⊞₂ b') m ∈ closure {w | ∃ y ∈ 𝒦, ∃ t : ℝ≥0, w = c y ⊞₂ t • b'} := by
    intro m hm
    induction m with
    | zero => exact subset_closure ⟨_, ray 0, 0, by rw [hc.smul]; simp [iteratedBox]⟩
    | succ m ih =>
      exact hc.box_mem_closure ray box (ih (by omega))
        (subset_closure ⟨x m, fun f _ _ _ hx => hx m hm, 1, by rw [one_smul]⟩)
  refine closure_minimal (t := {w | ip w (c (x n) ⊞₂ b') ≤ 0}) ?_
    (isClosed_le (continuous_coneInner.comp (Continuous.prodMk_left _)) continuous_const) (mem n le_rfl)
  rintro _ ⟨y, hy, t, rfl⟩
  have var : nrm (x n) ^ 2 + nrm y ^ 2 - 2 * ip y (tb x) ≤ dist (c (x n)) (c y) ^ 2 := by
    refine ge_of_tendsto' ((hc.dist_eq (x n) y).pow 2) (h.le_dist_ray ?_)
    filter_upwards [eventually_ge_atTop n] with j hj f hf hs hx
    refine hy f hf hs (h.tailBarycenter_swap hf hx) fun i hi => ?_
    rw [hx, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  have next : Par b' (c (tb x)) (c (x n) ⊞₂ b') := (hc.par _).symm.box hc.opp' (par_self hc.opp')
  have level : ip (c (x n) ⊞₂ b') b' = 0 := by
    have h₁ := hc.par (x n)
    rw [Par, hc.ip_eq, h.inner_tailBarycenter] at h₁
    rw [coneInner_comm, Par.inner_box_left_of_parallel hc.opp' (hc.par _).symm (par_self hc.opp'), coneInner_self, (opp_nrm hc.opp).1, hc.nrm_eq,
      coneInner_comm]
    linarith
  have h₂ := hc.par y
  rw [Par, hc.ip_eq] at h₂
  rw [dist_sq_eq, hc.nrm_eq, hc.nrm_eq, coneInner_comm (c _)] at var
  rw [Set.mem_ofPred_eq, coneInner_comm, Par.inner_box_of_parallel (opp_smul hc.opp' t) ((hc.par y).symm.smul_left t) (next.smul_left t),
    coneInner_smul_right, level, coneInner_comm, Par.inner_box_of_parallel hc.opp' (hc.par _).symm (hc.par y).symm]
  linarith

private theorem IsExchangeableSeq.norm_iteratedBox_tangent_sq_le (h : IsExchangeableSeq x) {c : X → Y} {b' : Y} (hc : IsTangent c (tb x) b') (n : ℕ) :
    nrm (iteratedBox (fun i => c (x i) ⊞₂ b') n) ^ 2 ≤ n * dist (x 0) (tb x) ^ 2 := by
  induction n with
  | zero => simp [iteratedBox]
  | succ n ih =>
    have one : nrm (c (x n) ⊞₂ b') ^ 2 = dist (x 0) (tb x) ^ 2 := by
      have h₁ := hc.par (x n)
      rw [Par, hc.ip_eq, h.inner_tailBarycenter] at h₁
      rw [nrm_box_sq, (opp_nrm hc.opp).1, hc.nrm_eq, hc.nrm_eq, h.nrm_eq, h.dist_tailBarycenter_sq]
      linarith
    rw [iteratedBox, nrm_box_sq, one]
    push_cast
    linarith [h.inner_partialSum_tangent_nonpos hc n]
end Cone
variable {K : Type} [Field K] {M N : FiniteLengthSystem.{0} K}
theorem cconv_keeps {n n' : M.F} (h : Fil.Opp n n') : IsClosedConvexNonempty {z | Fil.Keeps n n' z} := by
  simpa only [h.keeps_iff, Par] using cconv_par h
theorem closedConvex_setOf_inner_nonneg (u : M.F) : IsClosedConvexNonempty {z | 0 ≤ ip z u} := closedConvex_setOf_le_inner ⟨0, (coneInner_zero_left u).ge⟩
theorem IsExchangeableSeq.norm_iteratedBox_gr_sq_le {H : ℕ → M.F} (h : IsExchangeableSeq H) {c : FiniteLengthSystem.Degen M N} {b' : N.F} (hc : FiniteLengthSystem.IsGrAlong c (tb H) b')
    (n : ℕ) : nrm (iteratedBox (fun i => c.fil (H i) ⊞₂ b') n) ^ 2 ≤ n * dist (H 0) (tb H) ^ 2 :=
  h.norm_iteratedBox_tangent_sq_le ⟨degen_lip c, degen_smul c, degen_nrm c, hc.opp, fun y => (hc.opp.keeps_iff _).1 (hc.keeps y),
    hc.ip_eq, hc.dist_eq⟩ n

end AbcFoundations.JetTheory
