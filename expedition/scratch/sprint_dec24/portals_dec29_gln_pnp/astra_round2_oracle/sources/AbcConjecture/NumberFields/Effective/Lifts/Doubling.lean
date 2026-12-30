module
public import AbcConjecture.Foundations.JetTheory.Lifts.InductionStages
public import AbcConjecture.Foundations.JetTheory.Lifts.LocalPeriodicity
import AbcConjecture.Foundations.JetTheory.Lifts.Doubling.Depth
public import AbcConjecture.NumberFields.Effective.Lifts.Scale
public import AbcConjecture.NumberFields.Effective.Lifts.Doubling.Basic
public import AbcConjecture.NumberFields.Effective.Lifts.Doubling.Depth
public import AbcConjecture.NumberFields.Effective.Lifts.Doubling.Step
public import AbcConjecture.NumberFields.Effective.Lifts.Statement
public import AbcConjecture.NumberFields.Effective.Lifts.Variables
public import AbcConjecture.Foundations.JetTheory.Lifts.Doubling

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AbcFoundations.JetTheory
variable [AbcNumberFields.Lifts.LiftLevel]
open HCone
variable {A : Arith} {d : Degree A} {C : ℝ} {n C₀ : ℕ} (hA : HeightLaws d C) (h₀ : 10 ≤ C₀)
include hA h₀
theorem _root_.AbcNumberFields.Lifts.g_double (C₁ : ℝ) {κ : ℕ} (hκ : 3 ≤ κ)
    [AbcNumberFields.Lifts.Bd (n : ℝ)] [AbcNumberFields.Lifts.Bd (C₀ : ℝ)] [AbcNumberFields.Lifts.Bd (C₁ : ℝ)] [AbcNumberFields.Lifts.Bd (C : ℝ)] (hal0 : κ + 6 ≤ AbcNumberFields.Lifts.LiftLevel.al) : ∃ C' : ℕ, C' = 219 ∧ (∀ᶠ s : Sc in AbcNumberFields.Lifts.adm, ∀ (𝒮 : Fam A n C₀ s) (j : ℕ), j < n →
    ∀ α z ε₁ ε₂ D₁ D₂ : ℝ, 30 * s.Del n C₀ ≤ z → z ≤ C₁ * s.J → 1 / 2 ≤ α → α ≤ 1 →
    AtSize d 𝒮 (fun p => (𝒮 p).T.TowerInterpolant j α) (z / 2 + s.Del n C₀) ε₁ D₁ →
    AtSize d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (floorExpHalf z)) ε₂ D₂ →
    s.kk κ * (ε₁ + ε₂) ≤ √(wd s.eta) / (16 * √n * √s.t) → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
    AtSize d 𝒮 (fun p => (𝒮 p).T.TowerInterpolant j (α - 1 / s.kk κ)) z
      (ε₁ + ε₂ + 2 * s.eta * √(wd s.eta) / s.kk κ + s.er (κ + 5))
      (D₁ + D₂ + s.slope * Real.log (floorExpHalf z) + s.lam ^ C')) := by
  obtain ⟨C', eqn1, h⟩ := AbcNumberFields.Lifts.double (n := n) hA h₀ C₁ κ (AbcNumberFields.Lifts.lv (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [h,
    AbcNumberFields.Lifts.ev_ceil (κ := κ) (by omega)] with s h ⟨h₁, _, h₂⟩ 𝒮 j hj using h 𝒮 j (s.kk κ) hj h₁ h₂
omit hA in
theorem _root_.AbcNumberFields.Lifts.atSize_base {j a c : ℕ} (hj : j ≤ n) (h : AbcNumberFields.Lifts.SmallLifts d n C₀ j (a + 1) c) (hA : HeightLaws d C)
    [AbcNumberFields.Lifts.Bd (n : ℝ)] [AbcNumberFields.Lifts.Bd (C₀ : ℝ)] (hal0 : a + 2 ≤ AbcNumberFields.Lifts.LiftLevel.al) : ∀ᶠ s : Sc in AbcNumberFields.Lifts.adm,
    ∀ (𝒮 : Fam A n C₀ s) (z : ℝ), s.Del n C₀ ≤ z → z ≤ 30 * s.Del n C₀ →
    AtSize d 𝒮 (fun p => (𝒮 p).T.G j) z (s.er a) (s.lam ^ c) := by
  filter_upwards [h,
    AbcNumberFields.Lifts.transport (n := n) hA h₀,
    AbcNumberFields.Lifts.eventually_fit_of_hasSize n (C₀ := C₀) (by omega),
    AbcNumberFields.Lifts.ev_Del n (C₀ := C₀) (by omega),
    AbcNumberFields.Lifts.eventually_mul_pow_mul_er_le 2 0 a (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.eventually_mul_ti_one_le_er 1 (a + 1) (AbcNumberFields.Lifts.T_num (by norm_num)) (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.eventually_er_ti_pos_antitone,
    AbcNumberFields.Lifts.ev_t 1 (AbcNumberFields.Lifts.T_num (by norm_num)),
    AbcNumberFields.Lifts.ev_J_ge 1 (AbcNumberFields.Lifts.T_num (by norm_num))]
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
theorem _root_.AbcNumberFields.Lifts.g_T (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ)
    [AbcNumberFields.Lifts.Bd (n : ℝ)] [AbcNumberFields.Lifts.Bd (C₀ : ℝ)] [AbcNumberFields.Lifts.Bd (C₁ : ℝ)] [AbcNumberFields.Lifts.Bd (C : ℝ)] (hal0 : a' + 10 ≤ AbcNumberFields.Lifts.LiftLevel.al) : ∃ a : ℕ, a = a' + 9 ∧ (∀ c : ℕ, c + 225 ≤ AbcNumberFields.Lifts.LiftLevel.be → ∃ C' : ℕ, C' = c + 224 ∧ (
    AbcNumberFields.Lifts.SmallLifts d n C₀ (j + 1) a c → AbcNumberFields.Lifts.SizedLifts d n C₀ C₁ j a c → AbcNumberFields.Lifts.SizedLifts d n C₀ C₁ (j + 1) a' C')) := by
  refine ⟨a' + 3 + 6, by omega, fun c hbe0 => ?_⟩
  obtain ⟨c', eqn1, hdbl⟩ := AbcNumberFields.Lifts.g_double (n := n) hA h₀ C₁ (κ := a' + 3) (by omega) (AbcNumberFields.Lifts.lv (by intro _ _; omega))
  obtain ⟨M, eqn2, hM⟩ := AbcNumberFields.Lifts.ev_heights n h₀ C₁ c c' (AbcNumberFields.Lifts.lv (by intro _ _; omega))
  refine ⟨M + 1, by omega, fun hT0 hT => ?_⟩
  filter_upwards [hdbl,
    hM,
    hT,
    AbcNumberFields.Lifts.atSize_base (n := n) h₀ hj hT0 hA (AbcNumberFields.Lifts.lv (by intro _ _; omega)),
    AbcNumberFields.Lifts.ev_depth C₁,
    AbcNumberFields.Lifts.ev_ceil (κ := a' + 3) (by omega),
    AbcNumberFields.Lifts.ev_err_step (n := n) (Nat.zero_lt_of_lt hj) (a' + 3),
    AbcNumberFields.Lifts.ev_err_end a',
    AbcNumberFields.Lifts.ev_slope,
    AbcNumberFields.Lifts.eventually_window₂,
    AbcNumberFields.Lifts.eventually_er_ti_pos_antitone,
    AbcNumberFields.Lifts.ev_Del n (C₀ := C₀) (by omega),
    AbcNumberFields.Lifts.ev_pos]
    with s hdbl ⟨hB, hM⟩ hT hbase hdepth ⟨_, hk, hk'⟩ hstep hend ⟨σ, _⟩ hw ⟨pos, _⟩ ⟨hΔ, _⟩ ⟨ht, htl, _⟩ 𝒮 z hz hzJ
  clear hal0 hbe0 eqn1 eqn2
  change 0 ≤ s.slope at σ
  change s.t ^ (a' + 3) ≤ s.kk (a' + 3) at hk
  change (s.kk (a' + 3) : ℝ) ≤ _ at hk'
  set k : ℝ := (s.kk (a' + 3) : ℝ)
  have hk₀ : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hN : ∀ r ≤ ⌊5 * s.t⌋₊, (r : ℝ) ≤ 5 * s.t := fun r hr =>
    (Nat.cast_le.2 hr).trans (Nat.floor_le (by linarith))
  have hpow : ∀ m, 0 ≤ s.lam ^ m := fun m => pow_nonneg (by linarith) m
  have hn : 0 ≤ s.slope * (n * (s.Del n C₀ + 1)) := mul_nonneg σ (mul_nonneg n.cast_nonneg (by linarith))
  have unit : 0 ≤ s.er (a' + 3 + 6) + 2 * s.eta * √(wd s.eta) / k + s.er (a' + 3 + 5) := by
    have := hw.pos
    have := pos (a' + 3 + 6)
    have := pos (a' + 3 + 5)
    positivity
  let P : ℕ → ℝ → ℝ → Prop := fun r α z => AtSize d 𝒮 (fun p => (𝒮 p).T.TowerInterpolant j α) z (Double.err s (a' + 3) k r)
    (s.slope * (j + 1) * z + (r + 1) * s.lam ^ M)
  have base : ∀ r z, 10 * s.Del n C₀ ≤ z → z ≤ 30 * s.Del n C₀ → P r 1 z := fun r z h₁ h₂ => by
    simp only [P, Double.Ga_one_eq_G_succ]
    refine Double.atSize_mono (hbase 𝒮 z (by linarith) h₂) (le_add_of_nonneg_right (by positivity)) ?_
    have : 0 ≤ s.slope * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
    linarith [hpow c', mul_nonneg r.cast_nonneg (hpow M)]
  have step : ∀ r < ⌊5 * s.t⌋₊, ∀ α z, 30 * s.Del n C₀ ≤ z → z ≤ C₁ * s.J → 1 - r * (1 / k) ≤ α → α ≤ 1 →
      P r α (z / 2 + s.Del n C₀) → P (r + 1) (α - 1 / k) z := fun r hr α z h₁ h₂ a₁ a₂ H => by
    have hr' := hN r hr.le
    obtain ⟨-, q₁, q₂⟩ := Double.log_floor_exp_half_bounds (show 0 ≤ z by linarith)
    have q₀ : 0 ≤ Real.log (floorExpHalf z) := Real.log_natCast_nonneg _
    have half := (hend k r hk r.cast_nonneg hr').1
    have hD₂ := (hM j (z - Real.log (floorExpHalf z)) 0 (by linarith) (by linarith) (by linarith) (by linarith)).2
    refine Double.atSize_mono (hdbl 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) a₂ H
      (hT 𝒮 _ (by linarith) (by linarith)) (hstep k r hk₀ hk' hr')
      (hM _ _ r hj' (by linarith) (by linarith) hr').2 (by linarith [hpow c'])) (le_of_eq ?_) ?_
    · simp only [Double.err, Nat.cast_succ]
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
  have hw₀ : 0 ≤ ⌊5 * s.t⌋₊ * (1 / k) * √(wd s.eta) := by positivity
  refine ⟨y, hy.mono le_rfl ?_, Most.mono hl (by linarith) fun p hp E hE => ?_⟩
  · push_cast
    linarith [(hM 0 z _ n.cast_nonneg (by linarith) hzJ (hN _ le_rfl)).1]
  · have e := Double.dist_interpolation_succ (𝒮 p).T hj ⟨by linarith, hα'⟩ hE.1
    rw [← (𝒮 p).inc_dist] at e
    refine (dist_triangle _ _ _).trans ((add_le_add (hp E hE) e.le).trans (le_trans ?_ fin))
    gcongr
    linarith
set_option linter.unusedSectionVars false in
theorem _root_.AbcNumberFields.Lifts.sizedLifts_zero (C₁ : ℝ) (a : ℕ) : AbcNumberFields.Lifts.SizedLifts d n C₀ C₁ 0 a 0 := by
  filter_upwards [AbcNumberFields.Lifts.eventually_er_ti_pos_antitone,
    AbcNumberFields.Lifts.ev_t 0 (AbcNumberFields.Lifts.T_num (by norm_num))] with s ⟨pos, _⟩ ht 𝒮 z _ _ L _
  refine ⟨0, (IsRat.zero hA).mono (by linarith) (by simp), Most.of_forall (pos a).le fun p E hE => ?_⟩
  beta_reduce
  rw [(𝒮 p).T.G_zero E hE.1, Site.inc_zero]
  exact ((mean_reduction_and_norm_reduction p.1 0).2.trans nrm_zero).trans_le (pos a).le
end AbcFoundations.JetTheory
