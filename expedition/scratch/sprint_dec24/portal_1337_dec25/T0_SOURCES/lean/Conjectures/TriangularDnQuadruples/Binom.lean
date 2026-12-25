import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

/-!
# Half-integer binomial coefficients

`Ring.choose (k + 1/2) t`, the square-root binomial series, its integrality after multiplying by
`4 ^ t`, and the size estimates used by the Padé construction.
-/

namespace TriangularDnQuadruples

open Finset

noncomputable section

/-- An integer-valued real number. -/
def IsInt (x : ℝ) : Prop := ∃ z : ℤ, x = z

theorem IsInt.add {x y : ℝ} (hx : IsInt x) (hy : IsInt y) : IsInt (x + y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a + b, by push_cast; ring⟩

theorem IsInt.mul {x y : ℝ} (hx : IsInt x) (hy : IsInt y) : IsInt (x * y) := by
  obtain ⟨a, rfl⟩ := hx; obtain ⟨b, rfl⟩ := hy; exact ⟨a * b, by push_cast; ring⟩

theorem IsInt.intCast (z : ℤ) : IsInt z := ⟨z, rfl⟩

theorem IsInt.natCast (z : ℕ) : IsInt z := ⟨z, by simp⟩

theorem IsInt.pow {x : ℝ} (hx : IsInt x) (n : ℕ) : IsInt (x ^ n) := by
  obtain ⟨a, rfl⟩ := hx; exact ⟨a ^ n, by push_cast; ring⟩

theorem IsInt.sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, IsInt (f i)) :
    IsInt (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert j s hj ih =>
    rw [sum_insert hj]
    exact (h j (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem IsInt.neg_one_pow (n : ℕ) : IsInt ((-1 : ℝ) ^ n) := (IsInt.intCast (-1)).pow n |>.elim
  (fun z hz => ⟨z, by simpa using hz⟩)

/-- Recursion for `Ring.choose`: `(t+1) choose(r, t+1) = choose(r,t) (r - t)`. -/
theorem choose_succ_eq (r : ℝ) (t : ℕ) :
    Ring.choose r (t + 1) = Ring.choose r t * (r - t) / (t + 1) := by
  have h := Ring.choose_smul_choose r (Nat.le_succ t)
  rw [Nat.choose_succ_self_right, nsmul_eq_mul, show t.succ - t = 1 by omega,
    Ring.choose_one_right] at h
  rw [eq_div_iff (by positivity), mul_comm, ← h]
  push_cast; ring

/-- `choose(r+1, n+1) = choose(r, n) (r+1)/(n+1)`. -/
theorem choose_succ_succ_eq (r : ℝ) (n : ℕ) :
    Ring.choose (r + 1) (n + 1) = Ring.choose r n * (r + 1) / (n + 1) := by
  have h := Ring.choose_smul_choose (r + 1) (show 1 ≤ n + 1 by omega)
  rw [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, show n + 1 - 1 = n by omega,
    Nat.cast_one, add_sub_cancel_right] at h
  rw [eq_div_iff (by positivity), mul_comm, mul_comm (Ring.choose r n)]
  exact_mod_cast h

/-- The Padé binomial coefficients `b_t = binom(k + 1/2, t)`. -/
def bco (k t : ℕ) : ℝ := Ring.choose ((k : ℝ) + 1 / 2) t

theorem bco_zero (k : ℕ) : bco k 0 = 1 := Ring.choose_zero_right _

theorem bco_succ (k t : ℕ) : bco k (t + 1) = bco k t * ((k : ℝ) + 1 / 2 - t) / (t + 1) :=
  choose_succ_eq _ _

theorem bco_ne_zero (k t : ℕ) : bco k t ≠ 0 := by
  induction t with
  | zero => rw [bco_zero]; norm_num
  | succ t ih =>
    rw [bco_succ]
    refine div_ne_zero (mul_ne_zero ih ?_) (by positivity)
    intro h
    have h2 : (2 * k + 1 : ℝ) = 2 * t := by linarith
    have h3 : (2 * k + 1 : ℤ) = 2 * t := by exact_mod_cast h2
    omega

theorem bco_nonneg_le (k t : ℕ) (ht : t ≤ k + 1) :
    0 ≤ bco k t ∧ bco k t ≤ ((k + 1).choose t : ℝ) := by
  induction t with
  | zero => simp [bco_zero]
  | succ t ih =>
    obtain ⟨h0, h1⟩ := ih (by omega)
    rw [bco_succ]
    have hkt : (t : ℝ) ≤ k := by exact_mod_cast (show t ≤ k by omega)
    have hnn : 0 ≤ (k : ℝ) + 1 / 2 - t := by linarith
    refine ⟨by positivity, ?_⟩
    have hc : ((k + 1).choose (t + 1) : ℝ) * (t + 1) = ((k + 1).choose t) * ((k : ℝ) + 1 - t) := by
      have := Nat.choose_succ_right_eq (k + 1) t
      have h' : ((k + 1).choose (t + 1) * (t + 1) : ℝ) = ((k + 1).choose t * (k + 1 - t) : ℕ) := by
        exact_mod_cast this
      rw [h']; push_cast [show t ≤ k + 1 by omega]; ring
    rw [div_le_iff₀ (by positivity), hc]
    have : ((k + 1).choose t : ℝ) * ((k : ℝ) + 1 / 2 - t) ≤ ((k + 1).choose t) * ((k : ℝ) + 1 - t) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith

theorem abs_bco_succ_le (k t : ℕ) (ht : k + 1 ≤ t) : |bco k (t + 1)| ≤ |bco k t| := by
  rw [bco_succ, abs_div, abs_mul]
  have hkt : (k : ℝ) + 1 ≤ t := by exact_mod_cast ht
  rw [abs_of_pos (show (0 : ℝ) < t + 1 by positivity),
    abs_of_neg (show (k : ℝ) + 1 / 2 - t < 0 by linarith), div_le_iff₀ (by positivity)]
  have := abs_nonneg (bco k t)
  nlinarith

theorem abs_bco_le_of_ge (k N : ℕ) (hN : 3 * k ≤ N) (hk : 1 ≤ k) :
    |bco k N| ≤ |bco k (3 * k)| := by
  induction N, hN using Nat.le_induction with
  | base => exact le_rfl
  | succ N hN ih => exact (abs_bco_succ_le k N (by omega)).trans ih

theorem abs_bco_three_mul (k : ℕ) (hk : 1 ≤ k) :
    |bco k (3 * k)| ≤ 27 / 64 * (4 / 27) ^ k := by
  induction k, hk using Nat.le_induction with
  | base =>
    have : bco 1 3 = -1 / 16 := by
      simp only [bco_succ, bco_zero]; norm_num
    rw [show 3 * 1 = 3 by rfl, this]; norm_num
  | succ k hk ih =>
    have e1 : bco (k + 1) (3 * (k + 1)) = bco k (3 * k + 2) * ((k : ℝ) + 3 / 2) / (3 * k + 3) := by
      unfold bco
      rw [show 3 * (k + 1) = (3 * k + 2) + 1 by ring, show ((k + 1 : ℕ) : ℝ) + 1 / 2 =
        ((k : ℝ) + 1 / 2) + 1 by push_cast; ring, choose_succ_succ_eq]
      push_cast; ring
    have e2 : bco k (3 * k + 2) = bco k (3 * k) * ((k : ℝ) + 1 / 2 - 3 * k) / (3 * k + 1) *
        ((k : ℝ) + 1 / 2 - (3 * k + 1)) / (3 * k + 2) := by
      rw [bco_succ, bco_succ]; push_cast; ring
    rw [e1, e2]
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : (k : ℝ) + 1 / 2 - 3 * k = -(2 * k - 1 / 2) := by ring
    have h2 : (k : ℝ) + 1 / 2 - (3 * k + 1) = -(2 * k + 1 / 2) := by ring
    have hpos : 0 ≤ (2 * k - 1 / 2) * (2 * k + 1 / 2) * ((k : ℝ) + 3 / 2) /
        ((3 * k + 1) * (3 * k + 2) * (3 * k + 3)) :=
      div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) (by positivity)
    rw [h1, h2, show bco k (3 * k) * -(2 * k - 1 / 2) / (3 * k + 1) * -(2 * k + 1 / 2) / (3 * k + 2) *
        ((k : ℝ) + 3 / 2) / (3 * k + 3) = bco k (3 * k) * ((2 * k - 1 / 2) * (2 * k + 1 / 2) *
        ((k : ℝ) + 3 / 2) / ((3 * k + 1) * (3 * k + 2) * (3 * k + 3))) by field_simp,
      abs_mul, abs_of_nonneg hpos]
    have hr : (2 * k - 1 / 2) * (2 * k + 1 / 2) * ((k : ℝ) + 3 / 2) /
        ((3 * k + 1) * (3 * k + 2) * (3 * k + 3)) ≤ 4 / 27 := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    calc |bco k (3 * k)| * ((2 * k - 1 / 2) * (2 * k + 1 / 2) * ((k : ℝ) + 3 / 2) /
          ((3 * k + 1) * (3 * k + 2) * (3 * k + 3)))
        ≤ (27 / 64 * (4 / 27) ^ k) * (4 / 27) :=
          mul_le_mul ih hr hpos (by positivity)
      _ = 27 / 64 * (4 / 27) ^ (k + 1) := by ring

/-- `4^s binom(1/2, s)` as an integer: `1` for `s = 0`, `(-1)^(s-1) 2 C_{s-1}` otherwise. -/
def cHalf : ℕ → ℤ
  | 0 => 1
  | s + 1 => (-1) ^ s * 2 * (catalan s : ℤ)

theorem cHalf_eq (s : ℕ) : (cHalf s : ℝ) = 4 ^ s * Ring.choose (1 / 2 : ℝ) s := by
  induction s with
  | zero => simp [cHalf]
  | succ s ih =>
    rw [pow_succ, choose_succ_eq]
    rcases s with _ | s
    · simp [cHalf]; norm_num
    · have hc := succ_mul_catalan_eq_centralBinom s
      have hc2 := succ_mul_catalan_eq_centralBinom (s + 1)
      have hcb := Nat.succ_mul_centralBinom_succ s
      have key : ((s + 2 : ℕ) : ℝ) * (catalan (s + 1)) = 2 * (2 * s + 1) * catalan s := by
        have h1 : ((s + 1) * ((s + 2) * catalan (s + 1)) : ℕ) =
            ((s + 1) * (2 * (2 * s + 1) * catalan s) : ℕ) := by
          rw [hc2, hcb, ← hc]; ring
        have h2 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos s) h1
        exact_mod_cast h2
      rw [show (4 : ℝ) ^ (s + 1) * 4 * (Ring.choose (1 / 2) (s + 1) * (1 / 2 - ((s + 1 : ℕ) : ℝ)) /
          ((s + 1 : ℕ) + 1)) = (4 ^ (s + 1) * Ring.choose (1 / 2) (s + 1)) *
          (4 * (1 / 2 - ((s + 1 : ℕ) : ℝ)) / ((s + 1 : ℕ) + 1)) by ring, ← ih]
      simp only [cHalf]
      push_cast at key ⊢
      have hs : (s : ℝ) + 1 + 1 ≠ 0 := by positivity
      field_simp
      linear_combination (-(2:ℝ) * (-1) ^ s) * key

theorem isInt_four_pow_choose_half (s : ℕ) : IsInt (4 ^ s * Ring.choose (1 / 2 : ℝ) s) :=
  ⟨cHalf s, (cHalf_eq s).symm⟩

/-- `4^t binom(k + 1/2, t)` is an integer. -/
theorem isInt_four_pow_bco (k t : ℕ) : IsInt (4 ^ t * bco k t) := by
  unfold bco
  rw [Ring.add_choose_eq t (Commute.all _ _), mul_sum]
  refine IsInt.sum _ _ fun ij hij => ?_
  have hij' := mem_antidiagonal.mp hij
  rw [Ring.choose_natCast, ← hij', pow_add]
  have : (4 : ℝ) ^ ij.1 * 4 ^ ij.2 * ((k.choose ij.1 : ℕ) * Ring.choose (1 / 2 : ℝ) ij.2) =
      ((4 : ℝ) ^ ij.1 * (k.choose ij.1 : ℕ)) * (4 ^ ij.2 * Ring.choose (1 / 2 : ℝ) ij.2) := by ring
  rw [this]
  exact ((IsInt.natCast 4).pow _ |>.mul (IsInt.natCast _)).mul (isInt_four_pow_choose_half _)
    |> fun h => by simpa using h

/-- The square-root binomial series. -/
theorem hasSum_sqrt (y : ℝ) (hy : |y| < 1) :
    HasSum (fun r => Ring.choose (1 / 2 : ℝ) r * y ^ r) (Real.sqrt (1 + y)) := by
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := (1 / 2 : ℝ))).hasSum
    (y := y) (by simpa [Metric.mem_eball, edist_dist, Real.dist_eq] using hy)
  rw [zero_add, ← Real.sqrt_eq_rpow] at h
  convert h using 2 with r
  simp only [binomialSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- The power series of `√(1 + a X)`. -/
def Sser (b : ℝ) : PowerSeries ℝ := PowerSeries.mk fun r => Ring.choose (1 / 2 : ℝ) r * b ^ r

theorem coeff_one_add_pow (b : ℝ) (e i : ℕ) :
    PowerSeries.coeff i (((1 + Polynomial.C b * Polynomial.X) ^ e : Polynomial ℝ) :
      PowerSeries ℝ) = (e.choose i : ℝ) * b ^ i := by
  rw [Polynomial.coeff_coe, add_comm, add_pow]
  simp only [one_pow, mul_one, Polynomial.finsetSum_coeff, mul_pow, ← Polynomial.C_pow]
  simp_rw [mul_comm _ ((e.choose _ : Polynomial ℝ)), ← mul_assoc, ← Polynomial.C_eq_natCast,
    ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  split_ifs with h
  · ring
  · rw [Nat.choose_eq_zero_of_lt (by simpa using h)]; simp

/-- `coeff_n ((1 + bX)^e √(1 + bX)) = binom(e + 1/2, n) b^n`. -/
theorem coeff_pow_mul_Sser (b : ℝ) (e n : ℕ) :
    PowerSeries.coeff n ((((1 + Polynomial.C b * Polynomial.X) ^ e : Polynomial ℝ) :
      PowerSeries ℝ) * Sser b) = Ring.choose ((e : ℝ) + 1 / 2) n * b ^ n := by
  rw [PowerSeries.coeff_mul, Ring.add_choose_eq n (Commute.all _ _), sum_mul]
  refine sum_congr rfl fun ij hij => ?_
  rw [coeff_one_add_pow, Sser, PowerSeries.coeff_mk, Ring.choose_natCast, ← mem_antidiagonal.mp hij,
    pow_add]
  ring

/-- A polynomial times a convergent series. -/
theorem hasSum_coe_mul (p : Polynomial ℝ) (f : PowerSeries ℝ) (x F : ℝ)
    (h : HasSum (fun n => PowerSeries.coeff n f * x ^ n) F) :
    HasSum (fun n => PowerSeries.coeff n ((p : PowerSeries ℝ) * f) * x ^ n) (p.eval x * F) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.coe_add, add_mul, map_add, Polynomial.eval_add]
    exact hp.add hq
  | monomial j c =>
    rw [Polynomial.eval_monomial, Polynomial.coe_monomial]
    have hm : (PowerSeries.monomial j c : PowerSeries ℝ) = PowerSeries.C c * PowerSeries.X ^ j := by
      rw [← PowerSeries.monomial_zero_eq_C_apply, PowerSeries.X_pow_eq, PowerSeries.monomial_mul_monomial]
      simp
    rw [hm]
    rw [← hasSum_nat_add_iff' j]
    have hz : ∑ i ∈ range j, PowerSeries.coeff i (PowerSeries.C c * PowerSeries.X ^ j * f) * x ^ i
        = 0 := by
      refine sum_eq_zero fun i hi => ?_
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      rw [ite_eq_right (by simpa using hi)]; simp
    rw [hz, sub_zero]
    have := h.mul_left (c * x ^ j)
    convert this using 1
    · ext n
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega),
        Nat.add_sub_cancel, pow_add]
      ring

end

end TriangularDnQuadruples
