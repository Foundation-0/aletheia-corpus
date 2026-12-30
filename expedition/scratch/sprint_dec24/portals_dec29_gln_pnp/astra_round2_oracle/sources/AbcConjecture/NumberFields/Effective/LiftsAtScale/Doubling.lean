module
public import AbcConjecture.Foundations.JetTheory.Lifts.InductionStages
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity
import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.Depth
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Scale
public import AbcConjecture.NumberFields.Effective.LiftsAtScale.Doubling.Depth
public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
variable [AbcNumberFields.LiftsT.LiftLevelAtScale]
open HCone
variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ} (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.AbcNumberFields.LiftsT.g_double (C₁ : ℝ) {κ : ℕ} (hκ : 3 ≤ κ)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] [AbcNumberFields.LiftsT.Bd (C₁ : ℝ)] [AbcNumberFields.LiftsT.Bd (C : ℝ)] (hal0 : κ + 6 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.al) : ∃ C' : ℕ, C' = 219 ∧ (∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm, ∀ (𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s) (j : ℕ), j < n →
    ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.Del n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    AbcNumberFields.LiftsT.AtSize d 𝒮 (fun p => (𝒮 p).T.TowerInterpolant j α) (z / 2 + s.Del n C₀) ε₁ D₁ →
    AbcNumberFields.LiftsT.AtSize d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (floorExpHalf z)) ε₂ D₂ →
    (AbcNumberFields.LiftsT.kk s) κ * (ε₁ + ε₂) ≤ √(wd (AbcNumberFields.LiftsT.eta s)) / (16 * √n * √(AbcNumberFields.LiftsT.tt s)) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    AbcNumberFields.LiftsT.AtSize d 𝒮 (fun p => (𝒮 p).T.TowerInterpolant j (α - 1 / (AbcNumberFields.LiftsT.kk s) κ)) z
      (ε₁ + ε₂ + 2 * (AbcNumberFields.LiftsT.eta s) * √(wd (AbcNumberFields.LiftsT.eta s)) / (AbcNumberFields.LiftsT.kk s) κ + (AbcNumberFields.LiftsT.er s) (κ + 5))
      (D₁ + D₂ + (AbcNumberFields.LiftsT.slope s) * Real.log (floorExpHalf z) + s.lam ^ C')) := by
  obtain ⟨C', eqn1, h⟩ := AbcNumberFields.LiftsT.double (n := n) hA h₀ C₁ κ (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [h,
    AbcNumberFields.LiftsT.ev_ceil (κ := κ) (by omega)] with s h ⟨h₁, _, h₂⟩ 𝒮 j hj using h 𝒮 j ((AbcNumberFields.LiftsT.kk s) κ) hj h₁ h₂
omit hA in
theorem _root_.AbcNumberFields.LiftsT.atSize_base {j a c : ℕ} (hj : j ≤ n) (h : AbcNumberFields.LiftsT.SmallLifts d n C₀ j (a + 1) c) (hA : HeightLaws d C)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] (hal0 : a + 2 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.al) : ∀ᶠ s : Sc in AbcNumberFields.LiftsT.adm,
    ∀ (𝒮 : AbcNumberFields.LiftsT.Fam A n C₀ s) (z : ℝ), s.Del n C₀ ≤ z → z ≤ 30 * s.Del n C₀ →
    AbcNumberFields.LiftsT.AtSize d 𝒮 (fun p => (𝒮 p).T.G j) z ((AbcNumberFields.LiftsT.er s) a) (s.lam ^ c) := by
  filter_upwards [h,
    AbcNumberFields.LiftsT.transport (n := n) hA h₀,
    AbcNumberFields.LiftsT.eventually_fit_of_hasSize_atScale n (C₀ := C₀) (by omega),
    AbcNumberFields.LiftsT.ev_Del n (C₀ := C₀) (by omega),
    AbcNumberFields.LiftsT.eventually_mul_pow_mul_er_le_atScale 2 0 a (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.eventually_mul_ti_one_le_er_atScale 1 (a + 1) (AbcNumberFields.LiftsT.T_num (by norm_num)) (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale,
    AbcNumberFields.LiftsT.ev_t 1 (AbcNumberFields.LiftsT.T_num (by norm_num)),
    AbcNumberFields.LiftsT.ev_J_ge 1 (AbcNumberFields.LiftsT.T_num (by norm_num))]
    with s h htr fit ⟨hΔ, _, hbase⟩ her hti ⟨pos, _⟩ ht hJ 𝒮 z hz hz'
  clear hal0
  have hL := hasSize_sized (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.base n C₀ := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := C₀) hJ])) (one_le_pow₀ hJ)) hbase
  have size : Real.exp z ≤ s.sz n C₀ (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.Del n C₀) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.base n C₀ : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.Del, Real.exp_log (by linarith)]
      _ ≤ (s.base n C₀ : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := h 𝒮 _ (fit z _ hz hL) fun ω => (sized_le (by linarith) 0 ω).trans size
  rw [pow_zero, mul_one] at her
  exact htr 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.GIsNormalPoint j hj).eqv, (𝒮 p).T.G_le j hj⟩) hz hL hy hl
    (by linarith [pos (a + 1)]) (by linarith)
theorem _root_.AbcNumberFields.LiftsT.g_T (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ)
    [AbcNumberFields.LiftsT.Bd (n : ℝ)] [AbcNumberFields.LiftsT.Bd (C₀ : ℝ)] [AbcNumberFields.LiftsT.Bd (C₁ : ℝ)] [AbcNumberFields.LiftsT.Bd (C : ℝ)] (hal0 : a' + 10 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.al) : ∃ a : ℕ, a = a' + 9 ∧ (∀ c : ℕ, c + 225 ≤ AbcNumberFields.LiftsT.LiftLevelAtScale.be → ∃ C' : ℕ, C' = c + 224 ∧ (
    AbcNumberFields.LiftsT.SmallLifts d n C₀ (j + 1) a c → AbcNumberFields.LiftsT.SizedLifts d n C₀ C₁ j a c → AbcNumberFields.LiftsT.SizedLifts d n C₀ C₁ (j + 1) a' C')) := by
  refine ⟨a' + 3 + 6, by omega, fun c hbe0 => ?_⟩
  obtain ⟨c', eqn1, hdbl⟩ := AbcNumberFields.LiftsT.g_double (n := n) hA h₀ C₁ (κ := a' + 3) (by omega) (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  obtain ⟨M, eqn2, hM⟩ := AbcNumberFields.LiftsT.ev_heights n h₀ C₁ c c' (AbcNumberFields.LiftsT.lv (by intro _ _; omega))
  refine ⟨M + 1, by omega, fun hT0 hT => ?_⟩
  filter_upwards [hdbl,
    hM,
    hT,
    AbcNumberFields.LiftsT.atSize_base (n := n) h₀ hj hT0 hA (AbcNumberFields.LiftsT.lv (by intro _ _; omega)),
    AbcNumberFields.LiftsT.ev_depth C₁,
    AbcNumberFields.LiftsT.ev_ceil (κ := a' + 3) (by omega),
    AbcNumberFields.LiftsT.ev_err_step (n := n) (Nat.zero_lt_of_lt hj) (a' + 3),
    AbcNumberFields.LiftsT.ev_err_end a',
    AbcNumberFields.LiftsT.ev_slope,
    AbcNumberFields.LiftsT.eventually_window_atScale,
    AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale,
    AbcNumberFields.LiftsT.ev_Del n (C₀ := C₀) (by omega),
    AbcNumberFields.LiftsT.ev_pos]
    with s hdbl ⟨hB, hM⟩ hT hbase hdepth ⟨_, hk, hk'⟩ hstep hend ⟨σ, _⟩ hw ⟨pos, _⟩ ⟨hΔ, _⟩ ⟨ht, htl, _⟩ 𝒮 z hz hzJ
  clear hal0 hbe0 eqn1 eqn2
  change 0 ≤ (AbcNumberFields.LiftsT.slope s) at σ
  change (AbcNumberFields.LiftsT.tt s) ^ (a' + 3) ≤ (AbcNumberFields.LiftsT.kk s) (a' + 3) at hk
  change ((AbcNumberFields.LiftsT.kk s) (a' + 3) : ℝ) ≤ _ at hk'
  set k : ℝ := ((AbcNumberFields.LiftsT.kk s) (a' + 3) : ℝ)
  have hk₀ : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hN : ∀ r ≤ ⌊5 * (AbcNumberFields.LiftsT.tt s)⌋₊, (r : ℝ) ≤ 5 * (AbcNumberFields.LiftsT.tt s) := fun r hr =>
    (Nat.cast_le.2 hr).trans (Nat.floor_le (by linarith))
  have hpow : ∀ m, 0 ≤ s.lam ^ m := fun m => pow_nonneg (by linarith) m
  have hn : 0 ≤ (AbcNumberFields.LiftsT.slope s) * (n * (s.Del n C₀ + 1)) := mul_nonneg σ (mul_nonneg n.cast_nonneg (by linarith))
  have unit : 0 ≤ (AbcNumberFields.LiftsT.er s) (a' + 3 + 6) + 2 * (AbcNumberFields.LiftsT.eta s) * √(wd (AbcNumberFields.LiftsT.eta s)) / k + (AbcNumberFields.LiftsT.er s) (a' + 3 + 5) := by
    have := hw.pos
    have := pos (a' + 3 + 6)
    have := pos (a' + 3 + 5)
    positivity
  let P : ℕ → ℝ → ℝ → Prop := fun r α z => AbcNumberFields.LiftsT.AtSize d 𝒮 (fun p => (𝒮 p).T.TowerInterpolant j α) z (AbcNumberFields.LiftsT.err s (a' + 3) k r)
    ((AbcNumberFields.LiftsT.slope s) * (j + 1) * z + (r + 1) * s.lam ^ M)
  have base : ∀ r z, 10 * s.Del n C₀ ≤ z → z ≤ 30 * s.Del n C₀ → P r 1 z := fun r z h₁ h₂ => by
    simp only [P, Double.Ga_one_eq_G_succ]
    refine AbcNumberFields.LiftsT.atSize_mono (hbase 𝒮 z (by linarith) h₂) (le_add_of_nonneg_right (by positivity)) ?_
    have : 0 ≤ (AbcNumberFields.LiftsT.slope s) * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
    linarith [hpow c', mul_nonneg r.cast_nonneg (hpow M)]
  have step : ∀ r < ⌊5 * (AbcNumberFields.LiftsT.tt s)⌋₊, ∀ α z, 30 * s.Del n C₀ ≤ z → z ≤ C₁ * s.J → 1 - r * (1 / k) ≤ α → α ≤ 1 →
      P r α (z / 2 + s.Del n C₀) → P (r + 1) (α - 1 / k) z := fun r hr α z h₁ h₂ a₁ a₂ H => by
    have hr' := hN r hr.le
    obtain ⟨-, q₁, q₂⟩ := Double.log_floor_exp_half_bounds (show 0 ≤ z by linarith)
    have q₀ : 0 ≤ Real.log (floorExpHalf z) := Real.log_natCast_nonneg _
    have half := (hend k r hk r.cast_nonneg hr').1
    have hD₂ := (hM j (z - Real.log (floorExpHalf z)) 0 (by linarith) (by linarith) (by linarith) (by linarith)).2
    refine AbcNumberFields.LiftsT.atSize_mono (hdbl 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) a₂ H
      (hT 𝒮 _ (by linarith) (by linarith)) (hstep k r hk₀ hk' hr')
      (hM _ _ r hj' (by linarith) (by linarith) hr').2 (by linarith [hpow c'])) (le_of_eq ?_) ?_
    · simp only [AbcNumberFields.LiftsT.err, Nat.cast_succ]
      ring
    · have := mul_le_mul_of_nonneg_left (Double.size_count (Δ := s.Del n C₀) j.cast_nonneg hj'
        (by linarith) q₁ q₂) σ
      push_cast
      linarith
  obtain ⟨α, hα, hα', H⟩ := Double.depth_induction (by linarith) (by positivity) base step _ le_rfl z hz hzJ
    (hzJ.trans (hdepth.trans (le_mul_of_one_le_left (by positivity) (by linarith))))
  intro L hL
  obtain ⟨y, hy, hl⟩ := H L hL
  obtain ⟨half, fin⟩ := hend k _ hk (Nat.cast_nonneg _) (hN _ le_rfl)
  have hw₀ : 0 ≤ ⌊5 * (AbcNumberFields.LiftsT.tt s)⌋₊ * (1 / k) * √(wd (AbcNumberFields.LiftsT.eta s)) := by positivity
  refine ⟨y, hy.mono le_rfl ?_, Most.mono hl (by linarith) fun p hp E hE => ?_⟩
  · push_cast
    linarith [(hM 0 z _ n.cast_nonneg (by linarith) hzJ (hN _ le_rfl)).1]
  · have e := Double.dist_interpolation_succ (𝒮 p).T hj ⟨by linarith, hα'⟩ hE.1
    rw [← (𝒮 p).inc_dist] at e
    refine (dist_triangle _ _ _).trans ((add_le_add (hp E hE) e.le).trans (le_trans ?_ fin))
    gcongr
    linarith
set_option linter.unusedSectionVars false in
theorem _root_.AbcNumberFields.LiftsT.sizedLifts_zero (C₁ : ℝ) (a : ℕ) : AbcNumberFields.LiftsT.SizedLifts d n C₀ C₁ 0 a 0 := by
  filter_upwards [AbcNumberFields.LiftsT.eventually_er_ti_pos_antitone_atScale,
    AbcNumberFields.LiftsT.ev_t 0 (AbcNumberFields.LiftsT.T_num (by norm_num))] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.zero hA).mono (by linarith) (by simp), Most.of_forall (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.G_zero E hE.1, Site.inc_zero]
  exact ((mean_reduction_and_norm_reduction p.1 0).2.trans nrm_zero).trans_le (pos a).le
end AbcFoundations.JetTheory
