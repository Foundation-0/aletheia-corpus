import Mathlib.Data.Nat.Choose.Central
import Mathlib.Algebra.Order.Antidiag.Prod
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Euclidean.Triangle
open Finset
namespace AvianSync

/-- Convolution square of the central binomials. -/
theorem centralBinom_convolution (n : ℕ) :
    ∑ p ∈ antidiagonal n, Nat.centralBinom p.1 * Nat.centralBinom p.2 = 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : ∀ (m : ℕ), 2 * ∑ p ∈ antidiagonal m,
        p.1 * (Nat.centralBinom p.1 * Nat.centralBinom p.2)
        = m * ∑ p ∈ antidiagonal m, Nat.centralBinom p.1 * Nat.centralBinom p.2 := by
      intro m
      have h1 : ∑ p ∈ antidiagonal m, p.1 * (Nat.centralBinom p.1 * Nat.centralBinom p.2)
          = ∑ p ∈ antidiagonal m, p.2 * (Nat.centralBinom p.1 * Nat.centralBinom p.2) := by
        rw [← Finset.Nat.sum_antidiagonal_swap]
        refine Finset.sum_congr rfl fun p _ => ?_
        simp [mul_comm]
      rw [two_mul]
      nth_rewrite 2 [h1]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      rw [← add_mul, mem_antidiagonal.1 hp]
    have h2 : ∑ p ∈ antidiagonal (n + 1), p.1 * (Nat.centralBinom p.1 * Nat.centralBinom p.2)
        = 2 * (2 * ∑ p ∈ antidiagonal n, p.1 * (Nat.centralBinom p.1 * Nat.centralBinom p.2)
          + ∑ p ∈ antidiagonal n, Nat.centralBinom p.1 * Nat.centralBinom p.2) := by
      rw [Finset.Nat.sum_antidiagonal_succ]
      simp only [zero_mul, zero_add]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← mul_assoc, Nat.succ_mul_centralBinom_succ]; ring
    have h3 := hs (n + 1)
    rw [h2, hs n, ih] at h3
    have h4 : (n + 1) * ∑ p ∈ antidiagonal (n + 1), Nat.centralBinom p.1 * Nat.centralBinom p.2
        = (n + 1) * 4 ^ (n + 1) := by rw [← h3]; ring
    exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h4

/-- Taylor coefficient of `(1 - z)^(-1/2)`. -/
noncomputable def cb (n : ℕ) : ℝ := Nat.centralBinom n / 4 ^ n

theorem cb_nonneg (n : ℕ) : 0 ≤ cb n := by unfold cb; positivity
theorem cb_le_one (n : ℕ) : cb n ≤ 1 := by
  unfold cb; rw [div_le_one (by positivity)]; exact_mod_cast Nat.centralBinom_le_four_pow n

theorem cb_convolution (n : ℕ) : ∑ p ∈ antidiagonal n, cb p.1 * cb p.2 = 1 := by
  have h : ∀ p ∈ antidiagonal n, cb p.1 * cb p.2
      = ((Nat.centralBinom p.1 * Nat.centralBinom p.2 : ℕ) : ℝ) / 4 ^ n := by
    intro p hp
    rw [← mem_antidiagonal.1 hp]; unfold cb; push_cast; rw [pow_add]; field_simp
  rw [Finset.sum_congr rfl h, ← Finset.sum_div, ← Nat.cast_sum, centralBinom_convolution]
  push_cast; field_simp

/-- Zonal harmonic of degree `n`, i.e. the Legendre polynomial at `cos t`. -/
noncomputable def zonal (n : ℕ) (t : ℝ) : ℝ :=
  ∑ p ∈ antidiagonal n, cb p.1 * cb p.2 * Real.cos (((p.1 : ℝ) - p.2) * t)

theorem zonal_abs_le_one (n : ℕ) (t : ℝ) : |zonal n t| ≤ 1 := by
  rw [← cb_convolution n]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
  have h : 0 ≤ cb p.1 * cb p.2 := mul_nonneg (cb_nonneg _) (cb_nonneg _)
  rw [abs_mul, abs_of_nonneg h]
  exact mul_le_of_le_one_right h (Real.abs_cos_le_one _)

theorem zonal_aligned (n : ℕ) : zonal n 0 = 1 := by simp [zonal, cb_convolution]

/-- Newton potential expansion. -/
theorem zonal_generating {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (t : ℝ) :
    HasSum (fun n => zonal n t * r ^ n) (1 / √(1 - 2 * r * Real.cos t + r ^ 2)) := by
  set z : ℂ := r * Complex.exp (t * Complex.I) with hz
  have hzn : ‖z‖ = r := by
    rw [hz, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr0]
  have hsum : ∀ w : ℂ, ‖w‖ < 1 → Summable fun n => ‖(cb n : ℂ) * w ^ n‖ := by
    intro w hw
    refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
      (summable_geometric_of_lt_one (norm_nonneg w) hw)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (cb_nonneg n)]
    exact mul_le_of_le_one_left (by positivity) (cb_le_one n)
  let A : ℂ → ℂ := fun w => ∑' n, (cb n : ℂ) * w ^ n
  have hsq : ∀ w : ℂ, ‖w‖ < 1 → A w * A w = (1 - w)⁻¹ := by
    intro w hw
    simp only [A]
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hsum w hw) (hsum w hw),
      ← tsum_geometric_of_norm_lt_one hw]
    refine tsum_congr fun n => ?_
    have : ∀ p ∈ antidiagonal n, (cb p.1 : ℂ) * w ^ p.1 * ((cb p.2 : ℂ) * w ^ p.2)
        = ((cb p.1 * cb p.2 : ℝ) : ℂ) * w ^ n := by
      intro p hp
      rw [← mem_antidiagonal.1 hp, pow_add]; push_cast; ring
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul, ← Complex.ofReal_sum, cb_convolution]
    simp
  have hconj : A (starRingEnd ℂ z) = starRingEnd ℂ (A z) := by
    simp only [A]
    rw [Complex.conj_tsum]
    refine tsum_congr fun n => ?_
    simp
  have hzc : ‖starRingEnd ℂ z‖ < 1 := by rw [Complex.norm_conj, hzn]; exact hr
  have hz1 : ‖z‖ < 1 := by rw [hzn]; exact hr
  have hprod : A z * A (starRingEnd ℂ z) = ((‖A z‖ ^ 2 : ℝ) : ℂ) := by
    rw [hconj, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hden : ‖1 - z‖ ^ 2 = 1 - 2 * r * Real.cos t + r ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    have h1 : z.re = r * Real.cos t := by simp [hz, Complex.exp_ofReal_mul_I_re]
    have h2 : z.im = r * Real.sin t := by simp [hz, Complex.exp_ofReal_mul_I_im]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, h1, h2]
    linear_combination r ^ 2 * Real.sin_sq_add_cos_sq t
  have hval : ‖A z‖ ^ 2 = 1 / √(1 - 2 * r * Real.cos t + r ^ 2) := by
    rw [← hden, Real.sqrt_sq (norm_nonneg _), pow_two, ← norm_mul, hsq z hz1, norm_inv, one_div]
  have hcauchy := (summable_norm_sum_mul_antidiagonal_of_summable_norm (hsum z hz1)
    (hsum _ hzc)).of_norm.hasSum
  rw [← tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm (hsum z hz1) (hsum _ hzc)] at hcauchy
  have hre := Complex.hasSum_re hcauchy
  have e1 : ((∑' n, (cb n : ℂ) * z ^ n) * ∑' n, (cb n : ℂ) * (starRingEnd ℂ z) ^ n).re
      = 1 / √(1 - 2 * r * Real.cos t + r ^ 2) := by
    have : (∑' n, (cb n : ℂ) * z ^ n) * ∑' n, (cb n : ℂ) * (starRingEnd ℂ z) ^ n
        = A z * A (starRingEnd ℂ z) := rfl
    rw [this, hprod, Complex.ofReal_re, hval]
  rw [e1] at hre
  have hfun : (fun n => zonal n t * r ^ n) = fun n => (∑ p ∈ antidiagonal n,
      (cb p.1 : ℂ) * z ^ p.1 * ((cb p.2 : ℂ) * (starRingEnd ℂ z) ^ p.2)).re := by
    funext n
    rw [Complex.re_sum, zonal, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hcz : starRingEnd ℂ z = r * Complex.exp (-(t * Complex.I)) := by
      rw [hz, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]; simp
    have hterm : (cb p.1 : ℂ) * z ^ p.1 * ((cb p.2 : ℂ) * (starRingEnd ℂ z) ^ p.2)
        = ((cb p.1 * cb p.2 * r ^ n : ℝ) : ℂ)
          * Complex.exp (((((p.1 : ℝ) - p.2) * t : ℝ) : ℂ) * Complex.I) := by
      have h1 : Complex.exp (((((p.1 : ℝ) - p.2) * t : ℝ) : ℂ) * Complex.I)
          = Complex.exp (t * Complex.I) ^ p.1 * Complex.exp (-(t * Complex.I)) ^ p.2 := by
        rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [h1, hcz, hz, mul_pow, mul_pow, ← mem_antidiagonal.1 hp, pow_add]
      push_cast; ring
    rw [hterm, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    ring
  rw [hfun]
  exact hre

theorem geometric_tail {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (p : ℕ) :
    HasSum (fun n => r ^ (n + (p + 1))) (r ^ (p + 1) / (1 - r)) := by
  have h := (hasSum_geometric_of_lt_one hr0 hr).mul_left (r ^ (p + 1))
  rw [← div_eq_mul_inv] at h
  simpa only [pow_add, mul_comm] using h

theorem zonal_truncation {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (t : ℝ) (p : ℕ) :
    |1 / √(1 - 2 * r * Real.cos t + r ^ 2) - ∑ n ∈ range (p + 1), zonal n t * r ^ n|
      ≤ r ^ (p + 1) / (1 - r) := by
  have h := (hasSum_nat_add_iff' (p + 1)).2 (zonal_generating hr0 hr t)
  rw [← h.tsum_eq, ← Real.norm_eq_abs]
  refine tsum_of_norm_bounded (geometric_tail hr0 hr p) fun n => ?_
  rw [norm_mul, norm_pow, Real.norm_of_nonneg hr0, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (by positivity) (zonal_abs_le_one _ _)

/-- The constant is attained when source and target are aligned. -/
theorem zonal_truncation_sharp {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1) (p : ℕ) :
    1 / √(1 - 2 * r * Real.cos 0 + r ^ 2) - ∑ n ∈ range (p + 1), zonal n 0 * r ^ n
      = r ^ (p + 1) / (1 - r) := by
  have h := (hasSum_nat_add_iff' (p + 1)).2 (zonal_generating hr0 hr 0)
  simp only [zonal_aligned, one_mul] at h ⊢
  exact h.unique (geometric_tail hr0 hr p)

section Points
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Order-`p` far field of a unit source at `y` seen from `x`. -/
noncomputable def farField (p : ℕ) (x y : E) : ℝ :=
  ∑ n ∈ range (p + 1), zonal n (InnerProductGeometry.angle x y) * ‖y‖ ^ n / ‖x‖ ^ (n + 1)

theorem multipole_point {x y : E} (h : ‖y‖ < ‖x‖) (p : ℕ) :
    |1 / ‖x - y‖ - farField p x y|
      ≤ 1 / ‖x‖ * ((‖y‖ / ‖x‖) ^ (p + 1) / (1 - ‖y‖ / ‖x‖)) := by
  have hx : 0 < ‖x‖ := (norm_nonneg y).trans_lt h
  set r := ‖y‖ / ‖x‖ with hr
  set t := InnerProductGeometry.angle x y with ht
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := (div_lt_one hx).2 h
  have hy : ‖y‖ = r * ‖x‖ := by rw [hr]; field_simp
  have hd : ‖x - y‖ = ‖x‖ * √(1 - 2 * r * Real.cos t + r ^ 2) := by
    have h1 := InnerProductGeometry.norm_sub_sq_eq_norm_sq_add_norm_sq_sub_two_mul_norm_mul_norm_mul_cos_angle x y
    have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 * (1 - 2 * r * Real.cos t + r ^ 2) := by
      rw [pow_two, h1, ← ht, hy]; ring
    rw [← Real.sqrt_sq (norm_nonneg (x - y)), h2, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hx.le]
  have hf : farField p x y = 1 / ‖x‖ * ∑ n ∈ range (p + 1), zonal n t * r ^ n := by
    rw [farField, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← ht, hr, div_pow, pow_succ]; field_simp
  have hfac : 1 / (‖x‖ * √(1 - 2 * r * Real.cos t + r ^ 2))
        - 1 / ‖x‖ * ∑ n ∈ range (p + 1), zonal n t * r ^ n
      = 1 / ‖x‖ * (1 / √(1 - 2 * r * Real.cos t + r ^ 2)
        - ∑ n ∈ range (p + 1), zonal n t * r ^ n) := by
    rw [mul_sub, one_div_mul_one_div]
  rw [hd, hf, hfac, abs_mul, abs_of_pos (one_div_pos.2 hx)]
  exact mul_le_mul_of_nonneg_left (zonal_truncation hr0 hr1 t p) (one_div_pos.2 hx).le

/-- Cluster of sources of radius `a` seen from distance at least `R > a`. -/
theorem cluster_multipole_error {ι : Type*} (S : Finset ι) (m : ι → ℝ) (y : ι → E) {x : E}
    {a R : ℝ} (ha : 0 ≤ a) (haR : a < R) (hy : ∀ i ∈ S, ‖y i‖ ≤ a) (hx : R ≤ ‖x‖) (p : ℕ) :
    |∑ i ∈ S, m i / ‖x - y i‖ - ∑ i ∈ S, m i * farField p x (y i)|
      ≤ (∑ i ∈ S, |m i|) / R * ((a / R) ^ (p + 1) / (1 - a / R)) := by
  have hR : 0 < R := ha.trans_lt haR
  have hxp : 0 < ‖x‖ := hR.trans_le hx
  rw [← Finset.sum_sub_distrib, div_mul_eq_mul_div, Finset.sum_mul, Finset.sum_div]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have h1 : m i / ‖x - y i‖ - m i * farField p x (y i)
      = m i * (1 / ‖x - y i‖ - farField p x (y i)) := by ring
  have hq : ‖y i‖ / ‖x‖ ≤ a / R := div_le_div₀ ha (hy i hi) hR hx
  have hρ : a / R < 1 := (div_lt_one hR).2 haR
  have h2 := multipole_point (x := x) (y := y i) ((hy i hi).trans_lt (haR.trans_le hx)) p
  have h3 : 1 / ‖x‖ * ((‖y i‖ / ‖x‖) ^ (p + 1) / (1 - ‖y i‖ / ‖x‖))
      ≤ 1 / R * ((a / R) ^ (p + 1) / (1 - a / R)) := by
    apply mul_le_mul (one_div_le_one_div_of_le hR hx) _ _ (by positivity)
    · exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (by positivity) hq _)
        (by linarith) (by linarith)
    · exact div_nonneg (by positivity) (by linarith)
  rw [h1, abs_mul]
  calc |m i| * |1 / ‖x - y i‖ - farField p x (y i)|
      ≤ |m i| * (1 / R * ((a / R) ^ (p + 1) / (1 - a / R))) :=
        mul_le_mul_of_nonneg_left (h2.trans h3) (abs_nonneg _)
    _ = _ := by ring
end Points

/-- Aligned inverse-square (solid-angle) kernel: exact truncation error. -/
theorem inverse_square_tail {r : ℝ} (hr : r < 1) (p : ℕ) :
    1 / (1 - r) ^ 2 - ∑ n ∈ range (p + 1), ((n : ℝ) + 1) * r ^ n
      = r ^ (p + 1) / (1 - r) * ((p + 1) + 1 / (1 - r)) := by
  have h : 1 - r ≠ 0 := by linarith
  induction p with
  | zero => simp; field_simp; ring
  | succ p ih =>
    rw [Finset.sum_range_succ, ← sub_sub, ih]; push_cast; field_simp; ring

/-- Hence no constant independent of the order works for the solid-angle kernel. -/
theorem inverse_square_no_uniform_constant {r : ℝ} (hr0 : 0 < r) (hr : r < 1) (C : ℝ) :
    ∃ p : ℕ, C * (r ^ (p + 1) / (1 - r))
      < 1 / (1 - r) ^ 2 - ∑ n ∈ range (p + 1), ((n : ℝ) + 1) * r ^ n := by
  obtain ⟨p, hp⟩ := exists_nat_gt C
  refine ⟨p, ?_⟩
  have h1 : 0 < 1 - r := by linarith
  rw [inverse_square_tail hr, mul_comm C]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have : 0 < 1 / (1 - r) := by positivity
  linarith

/-- Number of zonal/tesseral coefficients through degree `p`. -/
theorem harmonic_count (p : ℕ) : ∑ n ∈ range (p + 1), (2 * n + 1) = (p + 1) ^ 2 := by
  induction p with
  | zero => simp
  | succ p ih => rw [Finset.sum_range_succ, ih]; ring

/-- Operation count: near field plus one expansion per target beats all pairs exactly when. -/
theorem cost_crossover {N k p : ℕ} (hN : 0 < N) :
    N * (k + (p + 1) ^ 2) < N * (N - 1) ↔ k + (p + 1) ^ 2 < N - 1 :=
  Nat.mul_lt_mul_left hN

/-- Projected shadows add exactly when they do not overlap. -/
theorem shadow_additive_iff {D : Type*} [DecidableEq D] (A B : Finset D) :
    (A ∪ B).card = A.card + B.card ↔ Disjoint A B := Finset.card_union_eq_card_add_card
end AvianSync
