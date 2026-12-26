/- Reading edition
Shows that eventually all admissible primes are at least 7, prime powers satisfy the
required bound bundle, and successive budget moduli carry the forward transfer data for
linear approaches.
-/

module
public import P.PrimeCoordinates.T.ThreePointTowerShiftEstimates
public import P.Arithmetic.E.ExplicitScaleRegimeBounds
public import P.PrimeCoordinates.S.ScaleRegimeRationalReductionBounds
public import P.PrimeCoordinates.M.ModularShiftApproximationBounds

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions
variable [ArithmeticCore.Scales.logT]
open MetricCone TowerApproximation
section Box
variable {s : Sc} {m q q' : ℕ} [NeZero m] [NeZero q] [NeZero q'] (B : Box q q')
variable (h : ModularShiftParams s m q q')
include h
end Box
theorem _root_.ArithmeticCore.Scales.eventually_goodPrime_ge_seven2 {C₀ : ℕ} (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ p : PrimeInDyadicInterval C₀ s.J, 7 ≤ (p.1 : ℕ) := by
  filter_upwards [ArithmeticCore.Scales.eventually_le_J 7 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s hIndexJ p
  exact_mod_cast (hIndexJ.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1
theorem _root_.ArithmeticCore.Scales.eventually_primePower_withinBounds (n C₀ : ℕ)
    [ArithmeticCore.Scales.Control (n : ℝ)] [ArithmeticCore.Scales.Control (C₀ : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ p : PrimeInDyadicInterval C₀ s.J,
    withinBounds ((p.1 : ℕ) ^ n) s.lam (ArithmeticCore.Scales.etaOfScale s) (2 * s.J⁻¹ ^ 4) (20 * s.lam)⁻¹ (ArithmeticCore.Scales.tOfScale s) := by
  filter_upwards [ArithmeticCore.Scales.eventually_log_J_le,
    ArithmeticCore.Scales.eventually_scale_pos,
    ArithmeticCore.Scales.eventually_entropy_error_le 1 (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_log (n * (C₀ + 1)) (ArithmeticCore.Scales.n_mul_succ_le_T n C₀),
    ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda 1 2 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_lambda 80 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_le_J 2 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with
    s hScaleCondition2 ⟨ht, hLe3, hLamPowLeJ⟩ conditionalEntropy_le_error_bound hn hl h80 hIndexJ p
  have hJPos : 0 < s.J := by linarith
  have hLamPos : 0 < s.lam := by linarith
  have hp0 : (0 : ℝ) < (p.1 : ℕ) := by exact_mod_cast p.1.2.pos
  have hLogPLe : Real.log (p.1 : ℕ) ≤ (C₀ + 1) * (ArithmeticCore.Scales.tOfScale s) :=
    calc Real.log (p.1 : ℕ) ≤ Real.log (s.J ^ (C₀ + 1)) :=
          Real.log_le_log hp0 (p.2.2.trans (by rw [pow_succ']; gcongr))
      _ ≤ (C₀ + 1) * (ArithmeticCore.Scales.tOfScale s) := by rw [Real.log_pow]; push_cast; exact mul_le_mul_of_nonneg_left hScaleCondition2 (by positivity)
  have hLogCardZModLeSq : Real.log (Fintype.card (ZMod ((p.1 : ℕ) ^ n))) ≤ (ArithmeticCore.Scales.tOfScale s) ^ 2 := by
    rw [ZMod.card, Nat.cast_pow, Real.log_pow]
    calc n * Real.log (p.1 : ℕ) ≤ n * ((C₀ + 1) * (ArithmeticCore.Scales.tOfScale s)) := by gcongr
      _ ≤ (ArithmeticCore.Scales.tOfScale s) ^ 2 := by nlinarith
  have inv : s.J⁻¹ ≤ 1 / 2 := by rw [one_div]; gcongr
  have share : 2 * s.J⁻¹ ^ 4 ≤ s.J⁻¹ ^ 3 := by
    rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by linarith)
  refine ⟨hLamPos.le, by unfold ArithmeticCore.Scales.etaOfScale; positivity, ?_, ⟨?_, ?_⟩, Real.sqrt_le_iff.2 ⟨by linarith, hLogCardZModLeSq⟩⟩
  · exact pow_le_one₀ (inv_nonneg.2 (by linarith))
      (inv_le_one_of_one_le₀ (by linarith))
  · exact share.trans ((pow_le_of_le_one (by positivity) (by linarith) (by norm_num)).trans inv)
  · have := conditionalEntropy_le_error_bound _ _ (by positivity) share (hLogCardZModLeSq.trans (by linarith))
    rw [Sc.invLambdaPow, pow_one, pow_one, ← le_div_iff₀' hLamPos] at this
    calc _ ≤ 4 * (s.lam⁻¹ / s.lam) := by gcongr
      _ ≤ (20 * s.lam)⁻¹ := by field_simp; linarith
theorem _root_.ArithmeticCore.Scales.eventually_forward_bounds_of_linear (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [ArithmeticCore.Scales.Control (n : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ (p : PrimeInDyadicInterval C₀ s.J) (k k' : ℕ), 1 ≤ k → k < k' →
    ModularShiftParams s ((p.1 : ℕ) ^ n) (s.budget n C₀ k') (s.budget n C₀ k) := by
  filter_upwards [ArithmeticCore.Scales.eventually_integerLift_sizeParams n (C₀ := C₀) (by omega),
    ArithmeticCore.Scales.eventually_size_and_log_bounds n (C₀ := C₀) (by omega),
    ArithmeticCore.Scales.eventually_le_J 18 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with
    s eventually_sizeParams_of_large_radius ⟨_, _, base⟩ hIndexJ p k k' hk hk'
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.baseSizeBound n C₀ :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.baseSizeBound n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have hLeBudget : ∀ i, 1 ≤ i → s.baseSizeBound n C₀ ≤ s.budget n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.two_le_budget _ _ _, s.two_le_budget _ _ _, fun X hX => (eventually_sizeParams_of_large_radius _ X (hLeBudget k' (by omega)) hX).2 p,
    fun Y hY => (eventually_sizeParams_of_large_radius _ Y (hLeBudget k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.budget n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.budget, Sc.budget]
    push_cast
    have pow : (1 : ℝ) ≤ s.baseSizeBound n C₀ ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.baseSizeBound n C₀ : ℝ) ^ k)   * s.J ^ 5 := by gcongr; linarith
      _ = (s.baseSizeBound n C₀ : ℝ) ^ k * (18 * s.J ^  5) := by ring
      _ ≤ (s.baseSizeBound n C₀ : ℝ) ^ k * s.baseSizeBound n C₀ := by gcongr
      _ ≤ (s.baseSizeBound n C₀ : ℝ) ^ k' := by rw [←   pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)
end AuxiliaryTheory.PrimeCoordinates.EquivariantPartitions
