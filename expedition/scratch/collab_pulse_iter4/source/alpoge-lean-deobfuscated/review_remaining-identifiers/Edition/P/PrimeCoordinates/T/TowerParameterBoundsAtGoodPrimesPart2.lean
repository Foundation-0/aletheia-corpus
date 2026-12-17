/- Reading edition
Defines a bundle of numerical conditions linking a scale, dimension n, constant C0 and
prime p, shows it holds eventually along the scale filter, and derives consequences such
as λ > 0 and budget ratio bounds.
-/

module
public import P.PrimeCoordinates.F.FixedProjectionsAndAckermannDistanceBoundsPart2
public import P.Arithmetic.E.ExplicitScaleRegimeBoundsPart2
public import P.PrimeCoordinates.S.ScaleRegimeBoxWitnessConstructionPart2
public import P.PrimeCoordinates.S.ScaleParameterSetConstraintsPart2

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace AuxiliaryTheory.PrimeCoordinates.TowerApproximation
variable [ArithmeticCore.Scales.logT]
open MetricCone
structure _root_.ArithmeticCore.Scales.ParameterSet (s : Sc) (n C₀ p : ℕ) : Prop where
  powerBound3 : 10 ≤ s.J
  t_lower_bound : 2 ≤ (ArithmeticCore.Scales.constT s)
  scaled_linear_term_le_fourth_pow : (n : ℝ) + 1 ≤ (ArithmeticCore.Scales.constT s)
  logEventually : (ArithmeticCore.Scales.constT s) ≤ s.lam
  sq_le : (ArithmeticCore.Scales.constT s) ^ 2 ≤ s.J
  hLamAck : 16 * s.lam ^ 2 * ackermannBound2 s ≤ 1
  hLogBound8 : ∀ k ≤ 2 * n + 51, Real.log (s.budget n C₀ k) ≤ s.J
  hLogLeSq : Real.log (p ^ n : ℕ) ≤ (ArithmeticCore.Scales.constT s) ^ 2
  ratio : ∀ k, 2 * (s.budget n C₀ k : ℝ) * s.J ^ 5 ≤ s.budget n C₀ (k + 1)
  budgetGrowth : ∀ k, 2 * (p : ℝ) ^ (n + 1) * s.J ^ 5 ≤ s.budget n C₀ (k + 1)
  hOneLeP : 1 ≤ p
theorem _root_.ArithmeticCore.Scales.eventually_scaled_bound_le_exception (c : ℕ)
    (hBeLower2 : 4 * c + 1 ≤ ArithmeticCore.Scales.logT.be) : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, s.lam ^ c * ackermannBound2 s ≤ s.invLambdaPow c := by
  filter_upwards [ArithmeticCore.Scales.eventually_entropy_error_le c (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_J 0 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s h h0
  clear hBeLower2
  exact h _ _ (by positivity) le_rfl le_rfl
theorem _root_.ArithmeticCore.Scales.eventually_good_prime_parameters (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [ArithmeticCore.Scales.Control (n : ℝ)] [ArithmeticCore.Scales.Control (C₀ : ℝ)] : ∀ᶠ s : Sc in ArithmeticCore.Scales.scaleFilter, ∀ p : PowerOfTwoConstraints C₀ s.J, ArithmeticCore.Scales.ParameterSet s n C₀ p.1 := by
  filter_upwards [ArithmeticCore.Scales.eventually_le_J 10 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_scale_pos,
    ArithmeticCore.Scales.eventually_le_log (n + 1) (ArithmeticCore.Scales.nat_succ_le_T n),
    ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda 1 2 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_scaled_bound_le_exception 3 (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_lambda 16 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
    ArithmeticCore.Scales.eventually_size_and_log_bounds n (by omega : 1 ≤ C₀),
    ArithmeticCore.Scales.eventually_mul_log_pow_le_lambda ((2 * n + 52) * ((n + 4) * C₀ + 21)) 1 (ArithmeticCore.Scales.prod_bound_le_T n C₀) (ArithmeticCore.Scales.affineLineGrading (by intro _ _; omega)),
    ArithmeticCore.Scales.eventually_le_log ((n + 4) * C₀ + 21) (ArithmeticCore.Scales.n_add_four_mul_add_le_T n C₀)]
    with s hIndexJ ⟨ht, hLe3, hLamPowLeJ⟩ hn hsq hκ hKappa11 ⟨_, hSecond8, hbase⟩ hLogBound28 hc p
  set b : ℝ := (s.base_proof n C₀ : ℝ) with hb
  set A := 2 * s.J ^ C₀ with hA
  have hp : ((p.1 : ℕ) : ℝ) ≤ A := p.2.2
  have hp1 : 1 ≤ (p.1 : ℕ) := p.1.2.one_le
  have hA2 : 2 ≤ A := by linarith [one_le_pow₀ (n := C₀) (by linarith : 1 ≤ s.J)]
  have hTenMulJFifthLeTwentieth : 10 * s.J ^ 5 ≤ s.J ^ 20 :=
    calc 10 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = s.J ^ 6 := by ring
      _ ≤ s.J ^ 20 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hJ1 : 1 ≤ s.J ^ 5 := one_le_pow₀ (by linarith)
  have hb1 : 10 * s.J ^ 5 ≤ b :=
    hTenMulJFifthLeTwentieth.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by linarith))).trans hbase)
  have hb2 : 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ b :=
    calc 2 * ((p.1 : ℕ) : ℝ) ^ (n + 1) * s.J ^ 5 ≤ (A * A) * A ^ (n + 1) * s.J ^ 20 := by
          gcongr <;> nlinarith
      _ = A ^ (n + 3) * s.J ^ 20 := by ring
      _ ≤ b := hbase
  have hBudgetCastEq : ∀ k, (s.budget n C₀ k : ℝ) = b ^ k + 2 := fun k => by simp [Sc.budget, hb]
  have hOneLeBPow : ∀ k : ℕ, 1 ≤ b ^ k := fun k => one_le_pow₀ (by linarith)
  refine ⟨hIndexJ, ht, hn, hLe3, by linarith, ?_, fun k hk => ?_, ?_, fun k => ?_, fun k => ?_, hp1⟩
  · have hti : s.invLambdaPow 3 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
    calc 16 * s.lam ^ 2 * ackermannBound2 s ≤ s.lam * s.lam ^ 2 * ackermannBound2 s := by gcongr; exact ackermann_bound_nonneg s
      _ = s.lam ^ 3 * ackermannBound2 s := by ring
      _ ≤ 1 := hκ.trans hti
  · have hk' : (k : ℝ) + 1 ≤ 2 * n + 52 := by exact_mod_cast (by omega : k + 1 ≤ 2 * n + 52)
    calc Real.log (s.budget n C₀ k) ≤ Real.log (b ^ (k + 1)) :=
          Real.log_le_log (by rw [hBudgetCastEq]; positivity) (by rw [hBudgetCastEq, pow_succ]; nlinarith [hOneLeBPow k])
      _ = (k + 1) * s.logSizeBound n C₀ := by rw [Real.log_pow, Sc.logSizeBound]; push_cast; rfl
      _ ≤ (2 * n + 52) * (((n + 4) * C₀ + 21) * (ArithmeticCore.Scales.constT s)) := by
          gcongr
      _ ≤ s.J := by linarith
  · have hP : ((p.1 : ℕ) : ℝ) ^ n ≤ b :=
      calc ((p.1 : ℕ) : ℝ) ^ n ≤ ((p.1 : ℕ) : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast hp1) (by omega)
        _ ≤ b := by nlinarith [pow_pos (show (0 : ℝ) < (p.1 : ℕ) by exact_mod_cast hp1) (n + 1)]
    calc Real.log ((p.1 : ℕ) ^ n : ℕ) ≤ s.logSizeBound n C₀ :=
          Real.log_le_log (by positivity) (by rwa [Nat.cast_pow])
      _ ≤ (ArithmeticCore.Scales.constT s) ^ 2 := by nlinarith
  · rw [hBudgetCastEq, hBudgetCastEq, pow_succ b]
    nlinarith [hOneLeBPow k, mul_le_mul_of_nonneg_left hb1 (zero_le_one.trans (hOneLeBPow k))]
  · rw [hBudgetCastEq, pow_succ b]
    nlinarith [hOneLeBPow k]
namespace ParameterSet
variable {s : Sc} {n C₀ p : ℕ} (h : ArithmeticCore.Scales.ParameterSet s n C₀ p)
include h
theorem _root_.ArithmeticCore.Scales.ParameterSet.two_le_J : 2 ≤ s.J := by linarith [h.powerBound3]
theorem _root_.ArithmeticCore.Scales.ParameterSet.eventually_lam_pos : 0 < s.lam := by linarith [h.t_lower_bound, h.logEventually]
theorem _root_.ArithmeticCore.Scales.ParameterSet.coe_level_param : (s.lambdaNNReal : ℝ) = s.lam := Real.coe_toNNReal _ h.eventually_lam_pos.le
theorem _root_.ArithmeticCore.Scales.ParameterSet.eta_of_scale_bounds : 0 ≤ (ArithmeticCore.Scales.etaOfScale s) ∧ (ArithmeticCore.Scales.etaOfScale s) ≤ 1 := by
  have ht : 2 ≤ (ArithmeticCore.Scales.constT s) := h.t_lower_bound
  exact ⟨by unfold ArithmeticCore.Scales.etaOfScale; positivity, pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))⟩
theorem _root_.ArithmeticCore.Scales.ParameterSet.upper_scale_bounds : s.lam ≤ upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam ∧ (upperScaleNN (ArithmeticCore.Scales.etaOfScale s) s.lam : ℝ) ≤ 2 * s.lam := by
  obtain ⟨h0, h1⟩ := h.eta_of_scale_bounds
  have := h.eventually_lam_pos
  rw [upperScaleNN, Real.coe_toNNReal _ (by unfold upperWindow; positivity), upperWindow]
  constructor <;> nlinarith
theorem _root_.ArithmeticCore.Scales.ParameterSet.variance_le_two : dyadicScale (ArithmeticCore.Scales.etaOfScale s) ≤ 1 := by
  obtain ⟨h0, h1⟩ := h.eta_of_scale_bounds
  refine (Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))).trans ?_
  rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
  linarith
theorem _root_.ArithmeticCore.Scales.ParameterSet.rho_one_le_and_coe (r : ℕ) : 1 ≤ (ArithmeticCore.Scales.rho2 s) r ∧ ((ArithmeticCore.Scales.rho2 s) r : ℝ) = (ArithmeticCore.Scales.constT s) ^ r := by
  have : 1 ≤ (ArithmeticCore.Scales.constT s) ^ r := one_le_pow₀ (by linarith [h.t_lower_bound])
  exact ⟨Real.one_le_toNNReal.2 this, Real.coe_toNNReal _ (by linarith)⟩
theorem _root_.ArithmeticCore.Scales.ParameterSet.four_mul_scale_bound_le_one {ϱ : ℝ} (hGammaLe10 : ϱ ≤ 2 * s.lam) : 4 * ϱ * ackermannBound2 s ≤ 1 := by
  have := ackermann_bound_nonneg s
  have h1 : 1 ≤ s.lam := by linarith [h.t_lower_bound, h.logEventually]
  have : ϱ * ackermannBound2 s ≤ 2 * s.lam ^ 2 * ackermannBound2 s := by gcongr; nlinarith
  nlinarith [h.hLamAck, mul_nonneg (sq_nonneg s.lam) (ackermann_bound_nonneg s)]
theorem _root_.ArithmeticCore.Scales.ParameterSet.log_card_prime_power_le_J [NeZero p] : Real.log (Fintype.card (ZMod (p ^ n))) ≤ s.J := by
  rw [ZMod.card]
  exact h.hLogLeSq.trans h.sq_le
theorem _root_.ArithmeticCore.Scales.ParameterSet.log_card_budget_le_J {k : ℕ} (hk : k ≤ 2 * n + 51) : Real.log (Fintype.card (ZMod (s.budget n C₀ k))) ≤ s.J := by
  rw [ZMod.card]
  exact h.hLogBound8 k hk
theorem _root_.ArithmeticCore.Scales.ParameterSet.eventually_div_le_add {m q : ℝ} (hq : 0 < q) (hm : m * s.J ^ 5 ≤ q) : m / q ≤ s.J⁻¹ ^ 5 := by
  have : 0 < s.J := by linarith [h.powerBound3]
  rwa [inv_pow, ← one_div, div_le_div_iff₀ hq (by positivity), one_mul]
theorem _root_.ArithmeticCore.Scales.ParameterSet.exists_rounded_average (a : ℕ) : 0 ≤ s.J⁻¹ ^ (a + 1) ∧ 10 * s.J⁻¹ ^ (a + 1) ≤ s.J⁻¹ ^ a := by
  have hIndexJ : 0 < s.J := by linarith [h.powerBound3]
  refine ⟨by positivity, ?_⟩
  rw [pow_succ, mul_left_comm]
  exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one hIndexJ]; exact h.powerBound3)
theorem _root_.ArithmeticCore.Scales.ParameterSet.prime_pow_le_succ : (p : ℝ) ^ n ≤ (p : ℝ) ^ (n + 1) := pow_le_pow_right₀ (by exact_mod_cast h.hOneLeP) (by omega)
theorem _root_.ArithmeticCore.Scales.ParameterSet.twice_prime_pow_le_budget_succ (k : ℕ) : 2 * (p : ℝ) ^ (n + 1) ≤ s.budget n C₀ (k + 1) :=
  (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [h.powerBound3]))).trans (h.budgetGrowth k)
theorem _root_.ArithmeticCore.Scales.ParameterSet.prime_pow_div_budget_le_inv_fifth (k : ℕ) : (p : ℝ) ^ n / s.budget n C₀ (k + 1) ≤ s.J⁻¹ ^ 5 := by
  refine h.eventually_div_le_add (by exact_mod_cast NeZero.pos _) (le_trans ?_ (h.budgetGrowth k))
  have := h.prime_pow_le_succ
  have : 0 < s.J := by linarith [h.powerBound3]
  gcongr
  nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) p) n]
end ParameterSet
end AuxiliaryTheory.PrimeCoordinates.TowerApproximation
