/- Reading edition
Defines bounded input and linear box lift conditions restricted to selected graded
families and proves the starting radius estimate and successor step.
-/

import P.Arithmetic.U.UniformTowerAndPrimeCombinationLifts

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates
variable [ArithmeticCore.Scales.logT]
open MetricCone
variable {A : ArithmeticModel} (d : DegreeTheory A) {C : ℝ} {n C₀ : ℕ} (𝒢 : ∀ s, ArithmeticCore.Scales.StructuralData A n C₀ s → Prop)
def _root_.ArithmeticCore.E.PreliminaryApproximation.HasBoundedInputLifts2 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ 𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s, 𝒢 s 𝒮 →
  ∀ V : SampleDomain → ℤ, HasUniformPrimePowerApproximations s n C₀ V → (∀ ω, |(V ω : ℝ)| ≤ s.budget n C₀ (ex n j)) → ∃ y, IsRat d y (ArithmeticCore.Scales.tOfScale s + 1) (s.lam ^ c) ∧
    ArithmeticCore.Scales.GoodApprox 𝒮 (ArithmeticCore.Scales.invLogPow s a) (ArithmeticCore.Scales.invLogPow s a) y (fun p => (𝒮 p).T.G j) V
def _root_.ArithmeticCore.E.PreliminaryApproximation.HasLinearBoxLiftBound2 (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ 𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s,
  𝒢 s 𝒮 → ∀ z : ℝ, 10 * s.logSizeBound n C₀ ≤ z → z ≤ C₁ * s.J → ArithmeticCore.Scales.HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.G j) z
    (ArithmeticCore.Scales.invLogPow s a) (ArithmeticCore.Scales.residueRatio s * j * z + s.lam ^ c)
variable {d 𝒢} (hA : DegreeEstimates d C) (h₀ : 10 ≤ C₀)
include hA h₀
omit hA in
theorem _root_.ArithmeticCore.E.PreliminaryApproximation.approximable_G_near_startRadius {j a c : ℕ} (hj : j ≤ n) (h : ArithmeticCore.E.PreliminaryApproximation.HasBoundedInputLifts2 d 𝒢 j (a + 1) c) (hA : DegreeEstimates d C)
    [ArithmeticCore.Scales.Control (n : ℝ)] [ArithmeticCore.Scales.Control (C₀ : ℝ)] (hAlBound2 : a + 2 ≤ ArithmeticCore.Scales.logT.al) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter,
    ∀ (𝒮 : ArithmeticCore.Scales.StructuralData A n C₀ s), 𝒢 s 𝒮 → ∀ z : ℝ, s.logSizeBound n C₀ ≤ z → z ≤ 30 * s.logSizeBound n C₀ →
    ArithmeticCore.Scales.HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.G j) z ((ArithmeticCore.Scales.invLogPow s) a) (s.lam ^ c) := by
  filter_upwards [h,
    ArithmeticCore.Scales.approximable_of_good_approx (n := n) hA h₀,
    ArithmeticCore.Scales.eventually_box_law_size_params n (C₀ := C₀) (by omega),
    ArithmeticCore.Scales.eventually_size_and_log_bounds n (C₀ := C₀) (by omega),
    ArithmeticCore.Scales.eventually_log_power_absorption 2 0 a (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_invLambda_le_invLogPow 1 (a + 1) (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_invPowers_pos_antitone,
    ArithmeticCore.Scales.eventually_le_log 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_le_J 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))]
    with s h hLim3 eventually_sizeParams_of_large_radius ⟨hΔ, _, hbase⟩ preliminary_input_proof hti ⟨pos, _⟩ ht hIndexJ 𝒮 h𝒢 z hz hz'
  clear hAlBound2
  have hL := centeredCoord_nearly_uniform (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.baseSizeBound n C₀ := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := C₀) hIndexJ])) (one_le_pow₀ hIndexJ)) hbase
  have size : Real.exp z ≤ s.budget n C₀ (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.logSizeBound n C₀) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.baseSizeBound n C₀ : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.logSizeBound, Real.exp_log (by linarith)]
      _ ≤ (s.baseSizeBound n C₀ : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := h 𝒮 h𝒢 _ (eventually_sizeParams_of_large_radius z _ hz hL) fun ω => (abs_centeredCoord_le_exp (by linarith) 0 ω).trans size
  rw [pow_zero, mul_one] at preliminary_input_proof
  exact hLim3 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.G_equivariant j hj).eqv, (𝒮 p).T.G_le_partition j hj⟩) hz hL hy hl
    (by linarith [pos (a + 1)]) (by linarith)
theorem _root_.ArithmeticCore.E.PreliminaryApproximation.graded_approximation_succ2 (C₁ : ℝ) {j : ℕ} (hj : j < n) (a' : ℕ)
    [ArithmeticCore.Scales.Control (n : ℝ)] [ArithmeticCore.Scales.Control (C₀ : ℝ)] [ArithmeticCore.Scales.Control (C₁ : ℝ)] [ArithmeticCore.Scales.Control (C : ℝ)] (hAlBound2 : a' + 10 ≤ ArithmeticCore.Scales.logT.al) : ∃ a : ℕ, a = a' + 9 ∧ (∀ c : ℕ, c + 225 ≤ ArithmeticCore.Scales.logT.be → ∃ C' : ℕ, C' = c + 224 ∧ (
    ArithmeticCore.E.PreliminaryApproximation.HasBoundedInputLifts2 d 𝒢 (j + 1) a c → ArithmeticCore.E.PreliminaryApproximation.HasLinearBoxLiftBound2 d 𝒢 C₁ j a c → ArithmeticCore.E.PreliminaryApproximation.HasLinearBoxLiftBound2 d 𝒢 C₁ (j + 1) a' C')) := by
  refine ⟨a' + 3 + 6, by omega, fun c hcLe => ?_⟩
  obtain ⟨c', hcProp, hApprox⟩ := ArithmeticCore.Scales.approximable_levelStep_sub_inv (n := n) hA h₀ C₁ (κ := a' + 3) (by omega) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  obtain ⟨M, hMPos, hM⟩ := ArithmeticCore.Scales.exists_iteration_degree_exponent n h₀ C₁ c c' (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega))
  refine ⟨M + 1, by omega, fun horizon hT => ?_⟩
  filter_upwards [hApprox,
    hM,
    hT,
    ArithmeticCore.E.PreliminaryApproximation.approximable_G_near_startRadius (n := n) h₀ hj horizon hA (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_mul_J_le_geometric_growth C₁,
    ArithmeticCore.Scales.eventually_ceil_pow_bounds (κ := a' + 3) (by omega),
    ArithmeticCore.Scales.eventually_scaled_iteration_error_le (n := n) (Nat.zero_lt_of_lt hj) (a' + 3),
    ArithmeticCore.Scales.eventually_total_iteration_error_le a',
    ArithmeticCore.Scales.eventually_scaled_variance_bounds,
    ArithmeticCore.Scales.eventually_unitIntervalModel,
    ArithmeticCore.Scales.eventually_invPowers_pos_antitone,
    ArithmeticCore.Scales.eventually_size_and_log_bounds n (C₀ := C₀) (by omega),
    ArithmeticCore.Scales.eventually_scale_pos]
    with s hApprox ⟨hB, hM⟩ hT hbase hPos20 ⟨_, hk, hk'⟩ hStepDistLe productConfig ⟨σ, _⟩ hw ⟨pos, _⟩ ⟨hΔ, _⟩ ⟨ht, hLe3, _⟩ 𝒮 h𝒢 z hz hzJ
  clear hAlBound2 hcLe hcProp hMPos
  change 0 ≤ (ArithmeticCore.Scales.residueRatio s) at σ
  change (ArithmeticCore.Scales.tOfScale s) ^ (a' + 3) ≤ (ArithmeticCore.Scales.levelStepCount s) (a' + 3) at hk
  change ((ArithmeticCore.Scales.levelStepCount s) (a' + 3) : ℝ) ≤ _ at hk'
  set k : ℝ := ((ArithmeticCore.Scales.levelStepCount s) (a' + 3) : ℝ)
  have hk₀ : 0 < k := lt_of_lt_of_le (by positivity) hk
  have hj' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have hN : ∀ r ≤ ⌊5 * (ArithmeticCore.Scales.tOfScale s)⌋₊, (r : ℝ) ≤ 5 * (ArithmeticCore.Scales.tOfScale s) := fun r hr =>
    (Nat.cast_le.2 hr).trans (Nat.floor_le (by linarith))
  have hLamPowNonneg : ∀ m, 0 ≤ s.lam ^ m := fun m => pow_nonneg (by linarith) m
  have hn : 0 ≤ (ArithmeticCore.Scales.residueRatio s) * (n * (s.logSizeBound n C₀ + 1)) := mul_nonneg σ (mul_nonneg n.cast_nonneg (by linarith))
  have unit : 0 ≤ (ArithmeticCore.Scales.invLogPow s) (a' + 3 + 6) + 2 * (ArithmeticCore.Scales.etaOfScale s) * √(windowLogWidth (ArithmeticCore.Scales.etaOfScale s)) / k + (ArithmeticCore.Scales.invLogPow s) (a' + 3 + 5) := by
    have := hw.pos
    have := pos (a' + 3 + 6)
    have := pos (a' + 3 + 5)
    positivity
  let P : ℕ → ℝ → ℝ → Prop := fun r α z => ArithmeticCore.Scales.HasBoxLawLifts d 𝒮 (fun p => (𝒮 p).T.interpolated j α) z (ArithmeticCore.Scales.iterErrorBudget s (a' + 3) k r)
    ((ArithmeticCore.Scales.residueRatio s) * (j + 1) * z + (r + 1) * s.lam ^ M)
  have base : ∀ r z, 10 * s.logSizeBound n C₀ ≤ z → z ≤ 30 * s.logSizeBound n C₀ → P r 1 z := fun r z h₁ h₂ => by
    simp only [P, LevelStepLifting.levelStep_one]
    refine ArithmeticCore.Scales.approximable_mono (hbase 𝒮 h𝒢 z (by linarith) h₂) (le_add_of_nonneg_right (by positivity)) ?_
    have : 0 ≤ (ArithmeticCore.Scales.residueRatio s) * (j + 1) * z := mul_nonneg (by positivity) (by linarith)
    linarith [hLamPowNonneg c', mul_nonneg r.cast_nonneg (hLamPowNonneg M)]
  have step : ∀ r < ⌊5 * (ArithmeticCore.Scales.tOfScale s)⌋₊, ∀ α z, 30 * s.logSizeBound n C₀ ≤ z → z ≤ C₁ * s.J → 1 - r * (1 / k) ≤ α → α ≤ 1 →
      P r α (z / 2 + s.logSizeBound n C₀) → P (r + 1) (α - 1 / k) z := fun r hr α z h₁ h₂ a₁ a₂ H => by
    have hr' := hN r hr.le
    obtain ⟨-, q₁, q₂⟩ := LevelStepLifting.floor_exp_half_log_bounds (show 0 ≤ z by linarith)
    have q₀ : 0 ≤ Real.log (halfExpFloor z) := Real.log_natCast_nonneg _
    have cellsFromWires := (productConfig k r hk r.cast_nonneg hr').1
    have hShiftedBound := (hM j (z - Real.log (halfExpFloor z)) 0 (by linarith) (by linarith) (by linarith) (by linarith)).2
    refine ArithmeticCore.Scales.approximable_mono (hApprox 𝒮 j hj α z _ _ _ _ h₁ h₂ (by linarith) a₂ H
      (hT 𝒮 h𝒢 _ (by linarith) (by linarith)) (hStepDistLe k r hk₀ hk' hr')
      (hM _ _ r hj' (by linarith) (by linarith) hr').2 (by linarith [hLamPowNonneg c'])) (le_of_eq ?_) ?_
    · simp only [ArithmeticCore.Scales.iterErrorBudget, Nat.cast_succ]
      ring
    · have := mul_le_mul_of_nonneg_left (LevelStepLifting.halving_cost_le (Δ := s.logSizeBound n C₀) j.cast_nonneg hj'
        (by linarith) q₁ q₂) σ
      push_cast
      linarith
  obtain ⟨α, hα, hα', H⟩ := LevelStepLifting.induction_by_halving_with_error (by linarith) (by positivity) base step _ le_rfl z hz hzJ
    (hzJ.trans (hPos20.trans (le_mul_of_one_le_left (by positivity) (by linarith))))
  intro L hL
  obtain ⟨y, hy, hl⟩ := H L hL
  obtain ⟨cellsFromWires, fin⟩ := productConfig k _ hk (Nat.cast_nonneg _) (hN _ le_rfl)
  have hw₀ : 0 ≤ ⌊5 * (ArithmeticCore.Scales.tOfScale s)⌋₊ * (1 / k) * √(windowLogWidth (ArithmeticCore.Scales.etaOfScale s)) := by positivity
  refine ⟨y, hy.mono le_rfl ?_, ForMostGoodPrimes.mono hl (by linarith) fun p hp E hE => ?_⟩
  · push_cast
    linarith [(hM 0 z _ n.cast_nonneg (by linarith) hzJ (hN _ le_rfl)).1]
  · have e := LevelStepLifting.dist_levelStep_next (𝒮 p).T hj ⟨by linarith, hα'⟩ hE.1
    rw [← (𝒮 p).dist_pushforward] at e
    refine (dist_triangle _ _ _).trans ((add_le_add (hp E hE) e.le).trans (le_trans ?_ fin))
    gcongr
    linarith

end AuxiliaryTheory.PrimeCoordinates
