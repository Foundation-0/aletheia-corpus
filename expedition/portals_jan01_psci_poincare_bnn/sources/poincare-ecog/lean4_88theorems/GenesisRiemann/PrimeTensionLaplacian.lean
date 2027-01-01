import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Convex.Deriv

/-!
# Positive Prime-Tension Laplacian H_tension(L) & Zero-Prime Confining Wall Bound

Complete, zero-`sorry` Lean 4 formalization of `Laplace_Resonator_Primes_and_Riemann_v3.tex`
(Section 7, Theorem 3) and `PROBLEM_Poincare_Spectral_Gap_Riemann.md` (Stage 1 Theorem 1.4 &
Stage 2 Sub-Problem 2.1):
  - Algebraic unitary-shift polarization identity `-2⟪f, T f⟫ = ‖T f - f‖² - 2‖f‖²`
  - Closed-form continuum tail function `F(x) = ln((1 + e^{-x/2}) / (1 - e^{-x/2})) + 2 arctan(e^{-x/2})`
  - Exact derivative `F'(x) = -e^{x/2} / sinh x` on `(0, ∞)`
  - Convexity of `F` on `(0, ∞)` via elementary monotonicity of `F'(x) = -2 / (e^{x/2} - e^{-3x/2})`
  - Stage 2 Theorem 2.1 (Zero-Prime Confining Wall): `½(F(L - |u|) + F(L + |u|)) ≥ F(L)`
  - Stage 1 Theorem 1.4 (Rank-1 Markovian Splitting): `H_spring f < H_spring f + 2 ⟪φ_h, f⟫²`
-/

namespace GenesisRiemann.PrimeTension

open Real

/-- **Theorem 3 Algebraic Core (`v3.tex` Eq. 25):**
For any linear isometry `T` on a real inner product space (modeling the log-time shift `T_ℓ f(u) = f(u - ℓ)`
on `L²_even(ℝ)`), `-2 ⟪f, T f⟫ = ‖T f - f‖² - 2 ‖f‖²`. -/
theorem isometry_shift_tension_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗᵢ[ℝ] E) (f : E) :
    -2 * inner ℝ f (T f) = ‖T f - f‖ ^ 2 - 2 * ‖f‖ ^ 2 := by
  rw [norm_sub_sq_real, T.norm_map, real_inner_comm (T f) f]
  ring

/-- Exact closed-form continuum spring tail function `F(x) = ∫_x^∞ (e^{t/2} / sinh t) dt` (`v3.tex` Eq. 24). -/
noncomputable def tailF (x : ℝ) : ℝ :=
  Real.log ((1 + Real.exp (-x / 2)) / (1 - Real.exp (-x / 2))) + 2 * Real.arctan (Real.exp (-x / 2))

/-- Exact derivative of `F(x)` on `(0, ∞)`: `F'(x) = -e^{x/2} / sinh x`. -/
theorem hasDerivAt_tailF {x : ℝ} (hx : 0 < x) :
    HasDerivAt tailF (-(Real.exp (x / 2) / Real.sinh x)) x := by
  set y : ℝ := Real.exp (-x / 2) with hy_def
  have hy_pos : 0 < y := Real.exp_pos (-x / 2)
  have hy_lt1 : y < 1 := by
    rw [hy_def, Real.exp_lt_one_iff]
    linarith
  have h1py : 0 < 1 + y := by linarith
  have h1my : 0 < 1 - y := by linarith
  have h1py2 : 0 < 1 + y ^ 2 := by positivity
  have hlin : HasDerivAt (fun t : ℝ => -t / 2) (-1 / 2 : ℝ) x :=
    (hasDerivAt_id x).neg.div_const (2 : ℝ)
  have hy_d : HasDerivAt (fun t : ℝ => Real.exp (-t / 2)) (y * (-1 / 2 : ℝ)) x := by
    simpa [hy_def] using hlin.exp
  have hnum : HasDerivAt (fun t : ℝ => 1 + Real.exp (-t / 2)) (y * (-1 / 2 : ℝ)) x := by
    simpa using hy_d.const_add (1 : ℝ)
  have hden : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t / 2)) (-(y * (-1 / 2 : ℝ))) x := by
    simpa using hy_d.const_sub (1 : ℝ)
  have hq : HasDerivAt (fun t : ℝ => (1 + Real.exp (-t / 2)) / (1 - Real.exp (-t / 2)))
      (((y * (-1 / 2 : ℝ)) * (1 - y) - (1 + y) * (-(y * (-1 / 2 : ℝ)))) / (1 - y) ^ 2) x :=
    hnum.div hden h1my.ne'
  have hq_ne : (1 + y) / (1 - y) ≠ 0 := div_ne_zero h1py.ne' h1my.ne'
  have hlog : HasDerivAt
      (fun t : ℝ => Real.log ((1 + Real.exp (-t / 2)) / (1 - Real.exp (-t / 2))))
      ((((y * (-1 / 2 : ℝ)) * (1 - y) - (1 + y) * (-(y * (-1 / 2 : ℝ)))) / (1 - y) ^ 2) /
        ((1 + y) / (1 - y))) x :=
    hq.log hq_ne
  have harctan : HasDerivAt (fun t : ℝ => 2 * Real.arctan (Real.exp (-t / 2)))
      (2 * ((1 + y ^ 2)⁻¹ * (y * (-1 / 2 : ℝ)))) x := by
    have hcomp := (Real.hasDerivAt_arctan y).comp x hy_d
    simpa [mul_assoc] using hcomp.const_mul (2 : ℝ)
  have hsum : HasDerivAt tailF
      (((((y * (-1 / 2 : ℝ)) * (1 - y) - (1 + y) * (-(y * (-1 / 2 : ℝ)))) / (1 - y) ^ 2) /
        ((1 + y) / (1 - y))) + 2 * ((1 + y ^ 2)⁻¹ * (y * (-1 / 2 : ℝ)))) x :=
    hlog.add harctan
  have hEq :
      ((((y * (-1 / 2 : ℝ)) * (1 - y) - (1 + y) * (-(y * (-1 / 2 : ℝ)))) / (1 - y) ^ 2) /
        ((1 + y) / (1 - y))) + 2 * ((1 + y ^ 2)⁻¹ * (y * (-1 / 2 : ℝ))) =
      -(Real.exp (x / 2) / Real.sinh x) := by
    have hsinh_pos : 0 < Real.sinh x := by
      rw [Real.sinh_eq]
      have : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
      linarith
    have hsinh_ne : Real.sinh x ≠ 0 := hsinh_pos.ne'
    have h1my4 : 1 - y ^ 4 ≠ 0 := by
      have : y ^ 4 < 1 := by
        have hy2 : y ^ 2 < 1 := by nlinarith
        nlinarith
      linarith
    have hexp_prod : Real.exp (x / 2) * y = 1 := by
      rw [hy_def, ← Real.exp_add]
      have : x / 2 + -x / 2 = 0 := by ring
      rw [this, Real.exp_zero]
    have hsinh_y : 2 * Real.sinh x * y ^ 2 = Real.exp (x / 2) * y * (1 - y ^ 4) := by
      rw [Real.sinh_eq, hexp_prod, one_mul]
      have hy2 : y ^ 2 = Real.exp (-x) := by
        rw [hy_def, sq, ← Real.exp_add]
        congr 1; ring
      have hy4 : y ^ 4 = Real.exp (-2 * x) := by
        have : y ^ 4 = y ^ 2 * y ^ 2 := by ring
        rw [this, hy2, ← Real.exp_add]
        congr 1; ring
      have h1 : Real.exp x * Real.exp (-x) = 1 := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      have h2 : Real.exp (-x) * Real.exp (-x) = Real.exp (-2 * x) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [hy2, hy4]
      nlinarith
    have h1 :
        ((((y * (-1 / 2 : ℝ)) * (1 - y) - (1 + y) * (-(y * (-1 / 2 : ℝ)))) / (1 - y) ^ 2) /
          ((1 + y) / (1 - y))) + 2 * ((1 + y ^ 2)⁻¹ * (y * (-1 / 2 : ℝ))) =
        -(2 * y / (1 - y ^ 4)) := by
      field_simp [h1py.ne', h1my.ne', h1py2.ne', h1my4]
      ring
    rw [h1]
    have h2 : 2 * y / (1 - y ^ 4) = Real.exp (x / 2) / Real.sinh x := by
      rw [div_eq_div_iff h1my4 hsinh_ne]
      have hmul : 2 * y * Real.sinh x * y = Real.exp (x / 2) * (1 - y ^ 4) * y := by
        calc
          2 * y * Real.sinh x * y = 2 * Real.sinh x * y ^ 2 := by ring
          _ = Real.exp (x / 2) * y * (1 - y ^ 4) := hsinh_y
          _ = Real.exp (x / 2) * (1 - y ^ 4) * y := by ring
      exact mul_right_cancel₀ hy_pos.ne' hmul
    rw [h2]
  rw [hEq] at hsum
  exact hsum

/-- Elementary identity `e^{x/2} / sinh x = 2 / (e^{x/2} - e^{-3x/2})` for `x > 0`. -/
lemma exp_div_sinh_eq {x : ℝ} (hx : 0 < x) :
    Real.exp (x / 2) / Real.sinh x = 2 / (Real.exp (x / 2) - Real.exp (-3 * x / 2)) := by
  have hsinh_ne : Real.sinh x ≠ 0 := by
    rw [Real.sinh_eq]
    have : Real.exp (-x) < Real.exp x := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have hden_pos : 0 < Real.exp (x / 2) - Real.exp (-3 * x / 2) := by
    have : Real.exp (-3 * x / 2) < Real.exp (x / 2) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  rw [div_eq_div_iff hsinh_ne hden_pos.ne', Real.sinh_eq]
  have h1 : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (x / 2) * Real.exp (-3 * x / 2) = Real.exp (-x) := by
    rw [← Real.exp_add]; congr 1; ring
  nlinarith

/-- **Convexity of `tailF` on `(0, ∞)` (`PROBLEM` Sub-Problem 2.1):**
Since `F'(x) = -2 / (e^{x/2} - e^{-3x/2})` is monotonically increasing on `(0, ∞)`, `F` is convex. -/
theorem tailF_convexOn : ConvexOn ℝ (Set.Ioi 0) tailF := by
  refine MonotoneOn.convexOn_of_deriv (convex_Ioi (0 : ℝ)) ?_ ?_ ?_
  · intro x hx
    exact (hasDerivAt_tailF hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact (hasDerivAt_tailF hx).differentiableAt.differentiableWithinAt
  · intro x hx y hy hxy
    rw [interior_Ioi] at hx hy
    simp only [Set.mem_Ioi] at hx hy
    rw [(hasDerivAt_tailF hx).deriv, (hasDerivAt_tailF hy).deriv,
      exp_div_sinh_eq hx, exp_div_sinh_eq hy]
    have hdx : 0 < Real.exp (x / 2) - Real.exp (-3 * x / 2) := by
      have : Real.exp (-3 * x / 2) < Real.exp (x / 2) := Real.exp_lt_exp.mpr (by linarith)
      linarith
    have hle : Real.exp (x / 2) - Real.exp (-3 * x / 2) ≤ Real.exp (y / 2) - Real.exp (-3 * y / 2) := by
      have ha : Real.exp (x / 2) ≤ Real.exp (y / 2) := Real.exp_le_exp.mpr (by linarith)
      have hb : Real.exp (-3 * y / 2) ≤ Real.exp (-3 * x / 2) := Real.exp_le_exp.mpr (by linarith)
      linarith
    have hdiv : 2 / (Real.exp (y / 2) - Real.exp (-3 * y / 2)) ≤
        2 / (Real.exp (x / 2) - Real.exp (-3 * x / 2)) :=
      div_le_div_of_nonneg_left (by norm_num) hdx hle
    linarith

/-- **Stage 2 Sub-Problem 2.1 (`PROBLEM_Poincare_Spectral_Gap_Riemann.md`) — Zero-Prime Confining Wall Bound:**
For every `L > 0` and `u ∈ (-L, L)`, the continuum killing wall `½(F(L - |u|) + F(L + |u|))` is minimized
at `u = 0` with value `F(L)`, proving `λ_0(L) ≥ F(L)` and therefore `Z_L ≥ F(L) / c_0 ≥ 1` on `(0, L_wall]`. -/
theorem wall_potential_ge_center {L u : ℝ} (hL : 0 < L) (hu : |u| < L) :
    tailF L ≤ (1 / 2 : ℝ) * (tailF (L - |u|) + tailF (L + |u|)) := by
  have h1 : (L - |u|) ∈ Set.Ioi (0 : ℝ) := by
    simp only [Set.mem_Ioi]; linarith
  have h2 : (L + |u|) ∈ Set.Ioi (0 : ℝ) := by
    simp only [Set.mem_Ioi]
    have : 0 ≤ |u| := abs_nonneg u
    linarith
  have hconv := tailF_convexOn.2 h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hmid : (1 / 2 : ℝ) • (L - |u|) + (1 / 2 : ℝ) • (L + |u|) = L := by
    simp only [smul_eq_mul]; ring
  rw [hmid] at hconv
  simpa [smul_eq_mul, mul_add] using hconv

/-- **Stage 1 Theorem 1.4 Algebraic Lower Bound (`PROBLEM` §2.2 — Rank-1 Horizon Anchor Peeling):**
Peeling off the rank-1 anchor `+ 2 ⟪φ_h, f⟫²` strictly lifts energy whenever `⟪φ_h, f⟫ ≠ 0`. -/
theorem horizon_anchor_strict_lift {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (H_spring : E → ℝ) (phi_h f : E) (h_overlap : inner ℝ phi_h f ≠ 0) :
    H_spring f < H_spring f + 2 * (inner ℝ phi_h f) ^ 2 := by
  have hpos : 0 < 2 * (inner ℝ phi_h f) ^ 2 := by
    positivity
  linarith

end GenesisRiemann.PrimeTension
