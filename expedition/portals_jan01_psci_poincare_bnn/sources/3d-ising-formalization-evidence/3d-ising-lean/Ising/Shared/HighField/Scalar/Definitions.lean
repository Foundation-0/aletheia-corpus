import Ising.Shared.Consequences.Correlations.LeeYangMeasure

/-!
# The high-field scalar `F*_K`: definitions, holomorphy and the pressure identity

Handoff package, claim HF-GLOBAL-SCALAR-v1 (`hf_scalar_statement.md`, `hf_scalar_proof.md`).

* `hfScalar K z = Σ_n b_n(K) zⁿ` is the physical high-field scalar `F*_K`, the sum of the Mayer
  series of the ferromagnet at coupling `K` in the activity `z = e^{-2h}`;
* `hfScalarMag F z = 1 - 2 z F'(z)` is the field magnetisation transform `M_F`;
* `HfScalarClass F` is the scalar candidate class `H` of the source;
* `hfScalarRadial F` is the radial limit `F(1⁻)` and `hfScalarZeroField K F = 3K + F(1⁻)` the
  zero-field value `p_F`.

For `K ≥ 0` the series has radius of convergence at least `1` (Lee–Yang bound `|b_n| ≤ 1/n`),
`F*_K` is holomorphic on the open unit disc with `F*_K(0) = 0`, and for a real field `h > 0`
`Ψ(K, h) = 3K + h + F*_K(e^{-2h})`.
-/

open Filter Topology Metric

namespace Ising3D

noncomputable section

/-- The physical high-field scalar `F*_K(z) = Σ_n b_n(K) zⁿ`: the sum of the power series whose
coefficients are the infinite-volume Mayer coefficients `mayerCoeff n K`. For `K ≥ 0` the series
converges on the open unit disc. -/
def hfScalar (K : ℝ) (z : ℂ) : ℂ := ∑' n : ℕ, (mayerCoeff n K : ℂ) * z ^ n

/-- The field magnetisation transform `M_F(z) = 1 - 2 z F'(z)` of a function `F`. -/
def hfScalarMag (F : ℂ → ℂ) (z : ℂ) : ℂ := 1 - 2 * z * deriv F z

/-- The scalar candidate class `H` of the source: `F` is holomorphic on the open unit disc,
`F 0 = 0`, `Re M_F ≥ 0` on the disc, and `M_F` is real with `0 ≤ M_F(x) ≤ 1` on the real
interval `(0, 1)` (the lower bound on the interval is the instance `z = x` of `Re M_F ≥ 0`). -/
structure HfScalarClass (F : ℂ → ℂ) : Prop where
  /-- `F` is holomorphic on the open unit disc. -/
  differentiableOn : DifferentiableOn ℂ F (ball 0 1)
  /-- `F` vanishes at the origin. -/
  map_zero : F 0 = 0
  /-- `Re M_F(z) ≥ 0` for `|z| < 1`. -/
  mag_re_nonneg : ∀ z : ℂ, ‖z‖ < 1 → 0 ≤ (hfScalarMag F z).re
  /-- `M_F(x)` is real for `0 < x < 1`. -/
  mag_im_eq_zero : ∀ x : ℝ, 0 < x → x < 1 → (hfScalarMag F x).im = 0
  /-- `M_F(x) ≤ 1` for `0 < x < 1`. -/
  mag_re_le_one : ∀ x : ℝ, 0 < x → x < 1 → (hfScalarMag F x).re ≤ 1

/-- The radial limit `F(1⁻) = lim_{x ↑ 1} Re F(x)` along the real axis (a genuine limit for `F`
in the class `H`, see `hfScalarRadial_tendsto`). -/
def hfScalarRadial (F : ℂ → ℂ) : ℝ := limUnder (𝓝[<] (1 : ℝ)) fun x : ℝ ↦ (F x).re

/-- The zero-field value `p_F = 3K + F(1⁻)` attached to a scalar `F` at coupling `K`. -/
def hfScalarZeroField (K : ℝ) (F : ℂ → ℂ) : ℝ := 3 * K + hfScalarRadial F

/-- Lee–Yang bound in the form `|n b_n(K)| ≤ 1`, for every `n` and `K ≥ 0`. -/
theorem hfScalar_abs_natCast_mul_mayerCoeff_le {K : ℝ} (hK : 0 ≤ K) (n : ℕ) :
    |(n : ℝ) * mayerCoeff n K| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h := abs_mayerCoeff_le_one_div K hK n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [abs_mul, abs_of_pos hn']
    calc (n : ℝ) * |mayerCoeff n K| ≤ n * (1 / n) := by gcongr
      _ = 1 := by field_simp

/-- `|b_n(K)| ≤ 1` for every `n` and `K ≥ 0`. -/
theorem hfScalar_abs_mayerCoeff_le_one {K : ℝ} (hK : 0 ≤ K) (n : ℕ) : |mayerCoeff n K| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [(mayerCoeff_spec K hK).2.1, abs_zero]
    exact zero_le_one
  · refine (abs_mayerCoeff_le_one_div K hK n hn).trans ?_
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [div_le_one (by linarith)]
    exact hn'

/-- For `K ≥ 0` the Mayer series converges absolutely on the open unit disc. -/
theorem hfScalar_summable {K : ℝ} (hK : 0 ≤ K) {z : ℂ} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ (mayerCoeff n K : ℂ) * z ^ n := by
  refine Summable.of_norm_bounded (g := fun n ↦ ‖z‖ ^ n)
    (summable_geometric_of_lt_one (norm_nonneg z) hz) fun n ↦ ?_
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (by positivity) (hfScalar_abs_mayerCoeff_le_one hK n)

/-- Termwise differentiation: for `K ≥ 0` and `|z| < 1`, `F*_K` has complex derivative
`Σ_n n b_n(K) z^{n-1}` at `z`. -/
theorem hfScalar_hasDerivAt {K : ℝ} (hK : 0 ≤ K) {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (hfScalar K) (∑' n : ℕ, ((n : ℂ) * (mayerCoeff n K : ℂ)) * z ^ (n - 1)) z := by
  obtain ⟨ρ, hzρ, hρ1⟩ := exists_between hz
  have hρ0 : 0 < ρ := (norm_nonneg z).trans_lt hzρ
  have hu : Summable fun n : ℕ ↦ ρ ^ (n - 1) := by
    rw [← summable_nat_add_iff 1]
    simpa using summable_geometric_of_lt_one hρ0.le hρ1
  refine hasDerivAt_tsum_of_isPreconnected (t := ball (0 : ℂ) ρ) (y₀ := 0) (y := z)
    (g := fun (n : ℕ) (y : ℂ) ↦ (mayerCoeff n K : ℂ) * y ^ n)
    (g' := fun (n : ℕ) (y : ℂ) ↦ ((n : ℂ) * (mayerCoeff n K : ℂ)) * y ^ (n - 1)) hu isOpen_ball
    (convex_ball 0 ρ).isPreconnected (fun n y _ ↦ ?_) (fun n y hy ↦ ?_) (mem_ball_self hρ0)
    (hfScalar_summable hK (by simp)) (mem_ball_zero_iff.2 hzρ)
  · have h := (hasDerivAt_pow n y).const_mul (mayerCoeff n K : ℂ)
    have e : ((n : ℂ) * (mayerCoeff n K : ℂ)) * y ^ (n - 1) =
        (mayerCoeff n K : ℂ) * ((n : ℂ) * y ^ (n - 1)) := by ring
    rw [e]
    exact h
  · have hy' : ‖y‖ ≤ ρ := (mem_ball_zero_iff.1 hy).le
    have hb : ‖(n : ℂ) * (mayerCoeff n K : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
      exact hfScalar_abs_natCast_mul_mayerCoeff_le hK n
    calc ‖((n : ℂ) * (mayerCoeff n K : ℂ)) * y ^ (n - 1)‖
        = ‖(n : ℂ) * (mayerCoeff n K : ℂ)‖ * ‖y‖ ^ (n - 1) := by rw [norm_mul, norm_pow]
      _ ≤ 1 * ρ ^ (n - 1) :=
          mul_le_mul hb (pow_le_pow_left₀ (norm_nonneg y) hy' _) (by positivity) zero_le_one
      _ = ρ ^ (n - 1) := one_mul _

/-- For `K ≥ 0` the scalar `F*_K` is holomorphic on the open unit disc. -/
theorem hfScalar_differentiableOn {K : ℝ} (hK : 0 ≤ K) :
    DifferentiableOn ℂ (hfScalar K) (ball 0 1) := fun _ hz ↦
  (hfScalar_hasDerivAt hK (mem_ball_zero_iff.1 hz)).differentiableAt.differentiableWithinAt

/-- For `K ≥ 0` the scalar `F*_K` is analytic at every point of the open unit disc. -/
theorem hfScalar_analyticOnNhd {K : ℝ} (hK : 0 ≤ K) : AnalyticOnNhd ℂ (hfScalar K) (ball 0 1) :=
  (hfScalar_differentiableOn hK).analyticOnNhd isOpen_ball

/-- `F*_K(0) = 0` for `K ≥ 0` (the Mayer series has no constant term). -/
theorem hfScalar_zero {K : ℝ} (hK : 0 ≤ K) : hfScalar K 0 = 0 := by
  unfold hfScalar
  rw [tsum_eq_single 0 fun n hn ↦ by simp [hn]]
  simp [(mayerCoeff_spec K hK).2.1]

/-- `z F*_K'(z) = Σ_n n b_n(K) zⁿ` for `K ≥ 0` and `|z| < 1`. -/
theorem hfScalar_mul_deriv {K : ℝ} (hK : 0 ≤ K) {z : ℂ} (hz : ‖z‖ < 1) :
    z * deriv (hfScalar K) z = ∑' n : ℕ, ((n : ℂ) * (mayerCoeff n K : ℂ)) * z ^ n := by
  rw [(hfScalar_hasDerivAt hK hz).deriv, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    rw [Nat.succ_sub_one, pow_succ]
    ring

/-- On the real interval `(0, 1)` the scalar `F*_K` is the real number
`Ψ(K, h) - 3K - h` with `x = e^{-2h}`, i.e. `h = -(log x)/2`. -/
theorem hfScalar_ofReal {K : ℝ} (hK : 0 ≤ K) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    hfScalar K (x : ℂ) =
      ((pressure (fun _ ↦ K) (-(Real.log x) / 2) - 3 * K + Real.log x / 2 : ℝ) : ℂ) := by
  have hs := (mayerCoeff_spec K hK).2.2.2 x hx0 hx1
  rw [← hs.tsum_eq, Complex.ofReal_tsum]
  unfold hfScalar
  refine tsum_congr fun n ↦ ?_
  push_cast
  rfl

/-- **The pressure identity, complex form.** For `K ≥ 0` and a real field `h > 0`,
`F*_K(e^{-2h})` is the real number `Ψ(K, h) - 3K - h`. -/
theorem hfScalar_exp {K : ℝ} (hK : 0 ≤ K) {h : ℝ} (hh : 0 < h) :
    hfScalar K ((Real.exp (-2 * h) : ℝ) : ℂ) =
      ((pressure (fun _ ↦ K) h - 3 * K - h : ℝ) : ℂ) := by
  rw [hfScalar_ofReal hK (Real.exp_pos _) (Real.exp_lt_one_iff.2 (by linarith)), Real.log_exp]
  have e : -(-2 * h) / 2 = h := by ring
  rw [e]
  push_cast
  ring

/-- **The pressure identity** `Ψ(K, h) = 3K + h + F*_K(e^{-2h})` of the source, for `K ≥ 0` and
a real field `h > 0`; the value `F*_K(e^{-2h})` is real. -/
theorem hfScalar_pressure_eq {K : ℝ} (hK : 0 ≤ K) {h : ℝ} (hh : 0 < h) :
    pressure (fun _ ↦ K) h = 3 * K + h + (hfScalar K ((Real.exp (-2 * h) : ℝ) : ℂ)).re ∧
      (hfScalar K ((Real.exp (-2 * h) : ℝ) : ℂ)).im = 0 := by
  rw [hfScalar_exp hK hh, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨by ring, rfl⟩

end

end Ising3D
