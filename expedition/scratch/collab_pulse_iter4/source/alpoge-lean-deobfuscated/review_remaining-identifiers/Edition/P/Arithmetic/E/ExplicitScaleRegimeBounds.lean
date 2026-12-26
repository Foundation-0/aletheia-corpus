/- Reading edition
Defines admissible scales through inequalities relating t, λ and J, then establishes
explicit power comparisons, inverse power estimates and lower bounds for the good prime
count.
-/

module

public import P.PrimeCoordinates.A.AsymptoticScalesAndExceptionalPrimes
import P.PrimeCoordinates.D.DyadicPrimeCountingLowerBound

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticCore.Scales
open AuxiliaryTheory AuxiliaryTheory.PrimeCoordinates

class logT where
  m : ℕ
  al : ℕ
  be : ℕ
  t : ℝ
  m_add_four_le_al : m + 4 ≤ al
  be_lower_bound : 530 ≤ be
def logT.T [K : logT] : ℝ := 10 ^ 6 * ((K.m : ℝ) + 1) ^ 3
def tOfScale [K : logT] (_s : Sc) : ℝ := K.t
def etaOfScale [logT] (s : Sc) : ℝ := (ArithmeticCore.Scales.tOfScale s)⁻¹ ^ 2
def invLogPow [logT] (s : Sc) (a : ℕ) : ℝ := (ArithmeticCore.Scales.tOfScale s)⁻¹ ^ a
def rho2 [logT] (s : Sc) (r : ℕ) : ℝ≥0 := ((ArithmeticCore.Scales.tOfScale s) ^ r).toNNReal
def levelStepCount [logT] (s : Sc) (κ : ℕ) : ℕ := ⌈(ArithmeticCore.Scales.tOfScale s) ^ κ⌉₊
def logT.withinBounds [K : logT] (s : Sc) : Prop := logT.T ≤ (ArithmeticCore.Scales.tOfScale s) ∧
    (ArithmeticCore.Scales.tOfScale s) ^ K.al ≤ s.lam ∧ s.lam ^ K.be ≤ s.J ∧
    Real.log s.J ≤ (ArithmeticCore.Scales.tOfScale s)
def scaleFilter [logT] : Filter Sc := 𝓟 {s | logT.withinBounds s}
class Control [K : logT] (x : ℝ) : Prop where
  le : x ≤ K.m

variable [K : logT]

theorem eventually_scale_iff {p : Sc → Prop} : (∀ᶠ s in scaleFilter, p s) ↔ ∀ s : Sc, logT.withinBounds s → p s := eventually_principal
theorem one_le_m_add_one : (1 : ℝ) ≤ (K.m : ℝ) + 1 := le_add_of_nonneg_left K.m.cast_nonneg
theorem le_T_of_le_mul {x : ℝ} (h : x ≤ 10 ^ 6 * ((K.m : ℝ) + 1)) : x ≤ logT.T :=
  h.trans (mul_le_mul_of_nonneg_left (le_self_pow₀ one_le_m_add_one (by norm_num)) (by norm_num))
theorem le_T_of_le_million {x : ℝ} (h : x ≤ 10 ^ 6) : x ≤ logT.T := le_T_of_le_mul (by linarith [one_le_m_add_one (K := K)])

theorem affineLineGrading {p : Prop} (h : K.m + 4 ≤ K.al → 530 ≤ K.be → p) : p := h K.m_add_four_le_al K.be_lower_bound

section Sites
variable (x : ℝ) [hx : Control x]
theorem le_T : x ≤ logT.T := le_T_of_le_mul (by linarith [hx.le, one_le_m_add_one (K := K)])
theorem two_mul_le_T : 2 * x ≤ logT.T := le_T_of_le_mul (by linarith [hx.le, one_le_m_add_one (K := K)])
theorem four_mul_le_T : 4 * x ≤ logT.T := le_T_of_le_mul (by linarith [hx.le, one_le_m_add_one (K := K)])
theorem eight_mul_le_T : 8 * x ≤ logT.T := le_T_of_le_mul (by linarith [hx.le, one_le_m_add_one (K := K)])
theorem six_add_six_mul_le_T : 6 + 6 * x ≤ logT.T := le_T_of_le_mul (by linarith [hx.le, one_le_m_add_one (K := K)])
theorem three_mul_add_one_le_T : 3 * x + 1 ≤ logT.T := le_T_of_le_mul (by linarith [hx.le, one_le_m_add_one (K := K)])
theorem two_mul_add_two_le_T : 2 * x + 2 ≤ logT.T := le_T_of_le_mul (by linarith [hx.le, one_le_m_add_one (K := K)])
end Sites
section Nat
variable (n : ℕ) [hn : Control (n : ℝ)]
theorem nat_succ_le_T : (n : ℝ) + 1 ≤ logT.T := le_T_of_le_mul (by linarith [hn.le, one_le_m_add_one (K := K)])
theorem mul_succ_le_T : 1600 * ((n : ℝ) + 1) ≤ logT.T := le_T_of_le_mul (by linarith [hn.le, one_le_m_add_one (K := K)])
theorem sq_mul_sqrt_le_T : (928 * √(n : ℝ)) ^ 2 ≤ logT.T := by
  rw [mul_pow, Real.sq_sqrt n.cast_nonneg]
  exact le_T_of_le_mul (by linarith [hn.le, one_le_m_add_one (K := K)])
theorem two_mul_sqrt_succ_le_T : 2 * √((n : ℝ) + 1) ≤ logT.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have : √((n : ℝ) + 1) ≤ n + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  exact le_T_of_le_mul (by linarith [hn.le, one_le_m_add_one (K := K)])
theorem mul_sqrt_le_T : 768 * √(n : ℝ) ≤ logT.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have : √(n : ℝ) ≤ n + 1 := Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
  exact le_T_of_le_mul (by linarith [hn.le, one_le_m_add_one (K := K)])
theorem four_mul_n_mul_le_T (x : ℝ) [hx : Control x] : 4 * n * x ≤ logT.T := by
  have h0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hm : (0 : ℝ) ≤ K.m := K.m.cast_nonneg
  have h₁ : (n : ℝ) * x ≤ K.m * K.m := (mul_le_mul_of_nonneg_left hx.le h0).trans (mul_le_mul_of_nonneg_right hn.le hm)
  unfold logT.T
  nlinarith [mul_nonneg hm hm, mul_nonneg hm (mul_nonneg hm hm)]
variable (C₀ : ℕ) [hC : Control (C₀ : ℝ)]
theorem mul_le_T_of_bounds {x y : ℝ} (hx : x ≤ 400 * (2 * n + 52)) (hy₀ : 0 ≤ y) (hy : y ≤ (n + 4) * C₀ + 23) : x * y ≤ logT.T := by
  have hm : (0 : ℝ) ≤ K.m := K.m.cast_nonneg
  have h₁ : x ≤ 20800 * ((K.m : ℝ) + 1) := by linarith [hn.le]
  have h₂ : ((n : ℝ) + 4) * C₀ ≤ (K.m + 4) * K.m := mul_le_mul (by linarith [hn.le]) hC.le C₀.cast_nonneg (by linarith)
  have h₃ : y ≤ 23 * ((K.m : ℝ) + 1) ^ 2 := by nlinarith [mul_nonneg hm hm]
  calc x * y ≤ 20800 * ((K.m : ℝ) + 1) * (23 * ((K.m : ℝ) + 1) ^ 2) := mul_le_mul h₁ h₃ hy₀ (by positivity)
    _ = 478400 * ((K.m : ℝ) + 1) ^ 3 := by ring
    _ ≤ logT.T := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
theorem four_hundred_mul_le_T {m : ℕ} (hm : m ≤ 2 * n + 51) : 400 * (((m : ℝ) + 1) * ((n + 4) * C₀ + 21)) ≤ logT.T := by
  have : (m : ℝ) ≤ 2 * n + 51 := by exact_mod_cast hm
  rw [← mul_assoc]
  exact mul_le_T_of_bounds n C₀ (by linarith) (by positivity) (by linarith)
theorem hundred_mul_le_T {k : ℕ} (hm : k ≤ 2 * n + 51) : 100 * ((k : ℝ) * ((n + 4) * C₀ + 21) + 2) ≤ logT.T := by
  refine le_trans ?_ (four_hundred_mul_le_T n C₀ hm)
  have h₁ : (0 : ℝ) ≤ ((n : ℝ) + 4) * C₀ := by positivity
  have h₂ : (0 : ℝ) ≤ (k : ℝ) * ((n + 4) * C₀ + 21) := by positivity
  nlinarith
theorem n_mul_succ_le_T : (n : ℝ) * (C₀ + 1) ≤ logT.T :=
  mul_le_T_of_bounds n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity)
    (by nlinarith [n.cast_nonneg (α := ℝ), C₀.cast_nonneg (α := ℝ)])
theorem n_add_four_mul_add_le_T : ((n : ℝ) + 4) * C₀ + 21 ≤ logT.T :=
  (one_mul _).symm.trans_le (mul_le_T_of_bounds n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith))
theorem prod_bound_le_T : (2 * (n : ℝ) + 52) * ((n + 4) * C₀ + 21) ≤ logT.T :=
  mul_le_T_of_bounds n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
theorem n_mul_bound_le_T : (n : ℝ) * ((n + 4) * C₀ + 22) ≤ logT.T :=
  mul_le_T_of_bounds n C₀ (by linarith [n.cast_nonneg (α := ℝ)]) (by positivity) (by linarith)
end Nat

theorem logT.withinBounds.pow_le_lam {s : Sc} (h : logT.withinBounds s) {a : ℕ} (ha : a ≤ K.al) :
    (ArithmeticCore.Scales.tOfScale s) ^ a ≤ s.lam :=
  (pow_le_pow_right₀ ((le_T_of_le_million (by norm_num)).trans h.1) ha).trans h.2.1
theorem logT.withinBounds.lam_pow_le_J {s : Sc} (h : logT.withinBounds s) {a : ℕ} (ha : a ≤ K.be) : s.lam ^ a ≤ s.J :=
  (pow_le_pow_right₀ (by simpa using h.pow_le_lam (Nat.zero_le _)) ha).trans h.2.2.1
theorem eventually_withinBounds : ∀ᶠ s : Sc in scaleFilter, logT.withinBounds s := eventually_scale_iff.2 fun _ h => h
theorem eventually_log_J_le : ∀ᶠ s : Sc in scaleFilter, Real.log s.J ≤ (ArithmeticCore.Scales.tOfScale s) :=
    eventually_withinBounds.mono fun _ h => h.2.2.2
theorem eventually_le_log (c : ℝ) (hc : c ≤ logT.T) : ∀ᶠ s : Sc in scaleFilter,
    c ≤ (ArithmeticCore.Scales.tOfScale s) := eventually_withinBounds.mono fun _ h => hc.trans h.1
theorem eventually_mul_log_pow_le_lambda (c : ℝ) (a : ℕ) (hT : c ≤ logT.T) (ha : a + 1 ≤ K.al) : ∀ᶠ s :
    Sc in scaleFilter, c * (ArithmeticCore.Scales.tOfScale s) ^ a ≤ s.lam := by
  filter_upwards [eventually_le_log c hT, eventually_le_log 0 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
      eventually_withinBounds] with s hc h0 h
  calc c * (ArithmeticCore.Scales.tOfScale s) ^ a ≤ (ArithmeticCore.Scales.tOfScale s) *
      (ArithmeticCore.Scales.tOfScale s) ^ a := by gcongr
    _ = (ArithmeticCore.Scales.tOfScale s) ^ (a + 1) := by ring
    _ ≤ s.lam := h.pow_le_lam ha
theorem eventually_le_lambda (c : ℝ) (hT : c ≤ logT.T) : ∀ᶠ s : Sc in scaleFilter,
    c ≤ s.lam := by simpa using eventually_mul_log_pow_le_lambda c 0 hT (ArithmeticCore.Scales.affineLineGrading
    (by intro _ _; omega))
theorem eventually_mul_lambda_pow_le_J (c : ℝ) (a : ℕ) (hT : c ≤ logT.T) (ha : a + 1 ≤ K.be) : ∀ᶠ s : Sc in scaleFilter,
    c * s.lam ^ a ≤ s.J := by
  filter_upwards [eventually_le_lambda c hT, eventually_le_lambda 0 (ArithmeticCore.Scales.le_T_of_le_million
      (by norm_num)), eventually_withinBounds] with s hc h0 h
  calc c * s.lam ^ a ≤ s.lam * s.lam ^ a := by gcongr
    _ = s.lam ^ (a + 1) := by ring
    _ ≤ s.J := h.lam_pow_le_J ha
theorem eventually_le_J (c : ℝ) (hT : c ≤ logT.T) : ∀ᶠ s : Sc in scaleFilter,
    c ≤ s.J := by simpa using eventually_mul_lambda_pow_le_J c 0 hT (ArithmeticCore.Scales.affineLineGrading
    (by intro _ _; omega))
theorem eventually_scale_pos : ∀ᶠ s : Sc in scaleFilter, 2 ≤ (ArithmeticCore.Scales.tOfScale s) ∧
    (ArithmeticCore.Scales.tOfScale s) ≤ s.lam ∧ s.lam ≤ s.J := by
  filter_upwards [eventually_le_log 2 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)), eventually_withinBounds] with s h2 h
  exact ⟨h2, by simpa using h.pow_le_lam (a := 1) (ArithmeticCore.Scales.affineLineGrading
      (by intro _ _; omega)), by simpa using h.lam_pow_le_J (a := 1) (ArithmeticCore.Scales.affineLineGrading
      (by intro _ _; omega))⟩
theorem eventually_two_pow_le_J (n : ℕ) [hn : Control (n : ℝ)] : ∀ᶠ s : Sc in scaleFilter, 2 ^ (n + 3) ≤ s.J := by
  have : n ≤ K.m := by exact_mod_cast hn.le
  filter_upwards [eventually_scale_pos, eventually_withinBounds] with s ⟨h2, _, hIndexJ⟩ h
  exact (pow_le_pow_left₀ (by norm_num) h2 _).trans ((h.pow_le_lam (ArithmeticCore.Scales.affineLineGrading
      (by intro _ _; omega))).trans hIndexJ)
omit K in
private theorem mul_pow_mul_inv_pow_le_inv_pow {c x : ℝ} (hx : 0 < x) (hc : c ≤ x) (b a : ℕ) :
    c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x⁻¹ ^ a :=
  calc c * x ^ b * x⁻¹ ^ (a + b + 1) ≤ x * x ^ b * x⁻¹ ^ (a + b + 1) := by gcongr
    _ = (x * x⁻¹) ^ (b + 1) * x⁻¹ ^ a := by ring
    _ = x⁻¹ ^ a := by rw [mul_inv_cancel₀ hx.ne', one_pow, one_mul]
theorem eventually_log_power_absorption (c : ℝ) (b a : ℕ) (hT : c ≤ logT.T) : ∀ᶠ s : Sc in scaleFilter,
    c * (ArithmeticCore.Scales.tOfScale s) ^ b * (ArithmeticCore.Scales.invLogPow s) (a +
    b + 1) ≤ (ArithmeticCore.Scales.invLogPow s) a := by
  filter_upwards [eventually_le_log c hT, eventually_le_log 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s hc h1
  exact mul_pow_mul_inv_pow_le_inv_pow (one_pos.trans_le h1) hc b a
theorem eventually_lambda_power_absorption (c : ℝ) (b a : ℕ) (hT : c ≤ logT.T) : ∀ᶠ s : Sc in scaleFilter,
    c * s.lam ^ b * s.invLambdaPow (a + b + 1) ≤ s.invLambdaPow a := by
  filter_upwards [eventually_le_lambda c hT, eventually_le_lambda 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s hc h1
  exact mul_pow_mul_inv_pow_le_inv_pow (one_pos.trans_le h1) hc b a
theorem eventually_invLambda_le_invLogPow (c : ℝ) (a : ℕ) (hT : c ≤ logT.T) (ha : a + 1 ≤ K.al) : ∀ᶠ s :
    Sc in scaleFilter, c * s.invLambdaPow 1 ≤ (ArithmeticCore.Scales.invLogPow s) a := by
  filter_upwards [eventually_mul_log_pow_le_lambda c a hT ha,
      eventually_le_log 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)), eventually_le_lambda 1
      (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s hc ht hl
  have hPowPos : 0 < (ArithmeticCore.Scales.tOfScale s) ^ a := by positivity
  rw [Sc.invLambdaPow, ArithmeticCore.Scales.invLogPow, pow_one, inv_pow, ← div_eq_mul_inv, ← one_div,
      div_le_div_iff₀ (by positivity) hPowPos, one_mul]
  exact hc
theorem eventually_one_le_invLogPow_mul_lambda (a : ℕ) (ha : a + 1 ≤ K.al) : ∀ᶠ s : Sc in scaleFilter,
    1 ≤ (ArithmeticCore.Scales.invLogPow s) a * s.lam := by
  filter_upwards [eventually_mul_log_pow_le_lambda 1 a (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)) ha,
      eventually_le_log 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s hc ht
  rw [ArithmeticCore.Scales.invLogPow, inv_pow, ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  exact hc
theorem eventually_invPowers_pos_antitone : ∀ᶠ s : Sc in scaleFilter, (∀ a, 0 < (ArithmeticCore.Scales.invLogPow s) a) ∧
    Antitone (ArithmeticCore.Scales.invLogPow s) ∧ (∀ a, 0 < s.invLambdaPow a) ∧ Antitone s.invLambdaPow := by
  filter_upwards [eventually_le_log 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)),
      eventually_le_lambda 1 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s ht hl
  refine ⟨fun a => by unfold ArithmeticCore.Scales.invLogPow; positivity, fun a b hab =>
      ?_, fun a => by unfold Sc.invLambdaPow; positivity,
    fun a b hab => ?_⟩
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ ht) hab
  · exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hl) hab
theorem eventually_size_and_log_bounds (n : ℕ) {C₀ : ℕ} (h : 1 ≤ C₀) [Control (n : ℝ)] : ∀ᶠ s : Sc in scaleFilter,
    20 ≤ s.logSizeBound n C₀ ∧
    s.logSizeBound n C₀ ≤ ((n + 4) * C₀ + 21) * (ArithmeticCore.Scales.tOfScale s) ∧
        (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 ≤ s.baseSizeBound n C₀ := by
  filter_upwards [eventually_le_J 2 (ArithmeticCore.Scales.le_T_of_le_million (by norm_num)), eventually_two_pow_le_J n,
      eventually_log_J_le, eventually_le_J 3 (ArithmeticCore.Scales.le_T_of_le_million
      (by norm_num))] with s h2 hn hScaleCondition2 h3
  set N := (n + 4) * C₀ + 20 with hN
  have hIndexJ : 0 < s.J := by linarith
  have hOneLeJPow : 1 ≤ s.J ^ N := one_le_pow₀ (by linarith)
  have hJPowLeBase : s.J ^ N ≤ s.baseSizeBound n C₀ := Nat.le_ceil _
  have hBaseLeJPowSucc : (s.baseSizeBound n C₀ : ℝ) ≤ s.J ^ (N + 1) :=
    calc (s.baseSizeBound n C₀ : ℝ) ≤ s.J ^ N + 1 := (Nat.ceil_lt_add_one (by positivity)).le
      _ ≤ s.J ^ N * 2 := by linarith
      _ ≤ s.J ^ N * s.J := by gcongr
      _ = s.J ^ (N + 1) := (pow_succ _ _).symm
  refine ⟨?_, ?_, le_trans ?_ hJPowLeBase⟩
  · have one : 1 ≤ Real.log s.J := (Real.le_log_iff_exp_le hIndexJ).2 (by linarith [Real.exp_one_lt_d9])
    have hTwentyLeN : (20 : ℝ) ≤ N := by exact_mod_cast Nat.le_add_left _ _
    calc (20 : ℝ) ≤ (N : ℝ) * Real.log s.J := hTwentyLeN.trans (le_mul_of_one_le_right N.cast_nonneg one)
      _ = Real.log (s.J ^ N) := (Real.log_pow _ _).symm
      _ ≤ s.logSizeBound n C₀ := Real.log_le_log (by positivity) hJPowLeBase
  · calc s.logSizeBound n C₀ ≤ Real.log (s.J ^ (N + 1)) := Real.log_le_log (by linarith) hBaseLeJPowSucc
      _ = ((n + 4) * C₀ + 21) * Real.log s.J := by rw [Real.log_pow, hN]; push_cast; ring
      _ ≤ ((n + 4) * C₀ + 21) * (ArithmeticCore.Scales.tOfScale s) :=
          mul_le_mul_of_nonneg_left hScaleCondition2 (by positivity)
  · have hC : (2 : ℝ) ^ (n + 3) ≤ s.J ^ C₀ := hn.trans (le_self_pow₀ (by linarith) (by omega))
    calc (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 = 2 ^ (n + 3) * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by ring
      _ ≤ s.J ^ C₀ * ((s.J ^ C₀) ^ (n + 3) * s.J ^ 20) := by gcongr
      _ = s.J ^ N := by rw [hN]; ring
theorem eventually_J_pow_nine_le_primeCount {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, s.J ^ 9 ≤ goodPrimeCount C₀ s.J := by
  filter_upwards [eventually_le_J (361 ^ 2) (ArithmeticCore.Scales.le_T_of_le_million (by norm_num))] with s hIndexJ
  have h1 : 1 ≤ s.J := le_trans (by norm_num) hIndexJ
  have hx : 1 ≤ s.J ^ C₀ := one_le_pow₀ h1
  set m := ⌊s.J ^ C₀⌋₊
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.le_floor (by exact_mod_cast hx)
  have hlt : s.J ^ C₀ < m + 1 := Nat.lt_floor_add_one _
  have hle : (m : ℝ) ≤ s.J ^ C₀ := Nat.floor_le (by positivity)
  have hsub : InfiniteDepthScaling.dyadicPrimes m ⊆ (Finset.Icc ⌈s.J ^ C₀⌉₊ ⌊2 * s.J ^ C₀⌋₊).filter Nat.Prime := by
    refine Finset.filter_subset_filter _ fun q hq => ?_
    obtain ⟨hLowerLtQ, hQLeUpper⟩ := Finset.mem_Ioc.1 hq
    refine Finset.mem_Icc.2 ⟨Nat.ceil_le.2 (hlt.le.trans (by exact_mod_cast hLowerLtQ)), Nat.le_floor ?_⟩
    have : (q : ℝ) ≤ 2 * m := by exact_mod_cast hQLeUpper
    linarith
  have hJPowTenLeTwiceM : s.J ^ 10 ≤ 2 * m := by linarith [pow_le_pow_right₀ h1 h]
  exact (InfiniteDepthScaling.pow_nine_le_card_dyadicPrimes hIndexJ hJPowTenLeTwiceM).trans (by exact_mod_cast Finset.card_le_card hsub)
theorem eventually_goodPrimeCount_pos {C₀ : ℕ} (h : 10 ≤ C₀) : ∀ᶠ s : Sc in scaleFilter, 0 < goodPrimeCount C₀ s.J := by
  filter_upwards [eventually_J_pow_nine_le_primeCount h, eventually_le_J 1 (ArithmeticCore.Scales.le_T_of_le_million
      (by norm_num))] with s hs h1
  exact_mod_cast (one_pos.trans_le (one_le_pow₀ h1)).trans_le hs

end ArithmeticCore.Scales
