import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.LinearAlgebra.Matrix.PosDef
namespace AvianSync

/-! Telegrapher modes -/
theorem dispersion_iff {χ : ℝ} (hχ : χ ≠ 0) (η J lam : ℝ) (ω : ℂ) :
    (χ : ℂ) * (-Complex.I * ω) ^ 2 + η * (-Complex.I * ω) + J * lam = 0
      ↔ (ω + Complex.I * (η / (2 * χ))) ^ 2 = J / χ * lam - (η / (2 * χ)) ^ 2 := by
  have hc : (χ : ℂ) ≠ 0 := by exact_mod_cast hχ
  have key : (ω + Complex.I * (η / (2 * χ))) ^ 2 - (J / χ * lam - (η / (2 * χ)) ^ 2)
      = -(1 / χ) * ((χ : ℂ) * (-Complex.I * ω) ^ 2 + η * (-Complex.I * ω) + J * lam) := by
    field_simp
    ring_nf
    simp only [Complex.I_sq]
    ring
  constructor
  · intro h
    rw [h, mul_zero] at key
    exact sub_eq_zero.1 key
  · intro h
    rw [h, sub_self] at key
    have := (mul_eq_zero.1 key.symm).resolve_left (by simp [hc])
    exact this

/-- Real-coefficient quadratic, complex root, split into real and imaginary parts. -/
theorem quad_root_parts {a b c : ℝ} {z : ℂ} (h : (a : ℂ) * z ^ 2 + b * z + c = 0) :
    a * (z.re ^ 2 - z.im ^ 2) + b * z.re + c = 0 ∧ z.im * (2 * a * z.re + b) = 0 := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [pow_two] at h1 h2
  constructor <;> nlinarith

theorem underdamped_root {χ η J lam : ℝ} (hχ : 0 < χ) (hJ : 0 < J)
    (hl : η ^ 2 / (4 * J * χ) < lam) {z : ℂ}
    (h : (χ : ℂ) * z ^ 2 + η * z + ((J * lam : ℝ) : ℂ) = 0) :
    z.re = -(η / (2 * χ)) ∧ z.im ^ 2 = J / χ * lam - (η / (2 * χ)) ^ 2 := by
  obtain ⟨h1, h2⟩ := quad_root_parts h
  rw [div_lt_iff₀ (by positivity)] at hl
  have him : z.im ≠ 0 := by
    intro h0
    rw [h0] at h1
    nlinarith [sq_nonneg (2 * χ * z.re + η)]
  have hre := (mul_eq_zero.1 h2).resolve_left him
  have hre' : z.re = -(η / (2 * χ)) := by field_simp; linarith
  refine ⟨hre', ?_⟩
  rw [hre'] at h1
  field_simp at h1 ⊢
  linarith

theorem overdamped_root {χ η J lam : ℝ} (hχ : 0 < χ) (hJ : 0 < J)
    (hl : lam < η ^ 2 / (4 * J * χ)) {z : ℂ}
    (h : (χ : ℂ) * z ^ 2 + η * z + ((J * lam : ℝ) : ℂ) = 0) : z.im = 0 := by
  obtain ⟨h1, h2⟩ := quad_root_parts h
  rw [lt_div_iff₀ (by positivity)] at hl
  by_contra him
  have hre := (mul_eq_zero.1 h2).resolve_left him
  have hpos : 0 < z.im ^ 2 := by positivity
  have hb : η = -(2 * χ * z.re) := by linarith
  subst hb
  nlinarith [mul_pos hχ hpos, mul_pos (mul_pos hχ hχ) hpos]

/-- Slow overdamped rate lies between `J lam / eta` and `2 J lam / eta`. -/
theorem slow_rate_bounds {χ η J lam : ℝ} (hχ : 0 < χ) (hη : 0 < η) (hJ : 0 < J)
    (hl0 : 0 < lam) (hl : 4 * χ * J * lam ≤ η ^ 2) :
    J * lam / η ≤ (η - √(η ^ 2 - 4 * χ * J * lam)) / (2 * χ) ∧
      (η - √(η ^ 2 - 4 * χ * J * lam)) / (2 * χ) ≤ 2 * (J * lam / η) := by
  set r := √(η ^ 2 - 4 * χ * J * lam) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = η ^ 2 - 4 * χ * J * lam := Real.sq_sqrt (by linarith)
  have hrη : r ≤ η := by
    have : 0 < χ * J * lam := by positivity
    nlinarith
  have hid : (η - r) / (2 * χ) = 2 * J * lam / (η + r) := by
    rw [div_eq_div_iff (by positivity) (by positivity)]; nlinarith
  rw [hid]
  constructor
  · rw [div_le_div_iff₀ hη (by positivity)]
    have : 0 < J * lam := by positivity
    nlinarith
  · rw [div_le_iff₀ (by positivity)]
    have h3 : 0 < J * lam / η := by positivity
    have h4 : J * lam / η * η = J * lam := by field_simp
    nlinarith [mul_nonneg h3.le hr0]

/-- Lowest mode of a segment with free ends: `lam = (pi/L)^2`. -/
theorem critical_diameter {χ η J L : ℝ} (hχ : 0 < χ) (hη : 0 < η) (hJ : 0 < J) (hL : 0 < L) :
    η ^ 2 / (4 * J * χ) < (Real.pi / L) ^ 2 ↔ L < 2 * Real.pi * √(J * χ) / η := by
  have hs : 0 < √(J * χ) := Real.sqrt_pos.2 (by positivity)
  have hs2 : √(J * χ) ^ 2 = J * χ := Real.sq_sqrt (by positivity)
  have hπ := Real.pi_pos
  have e : η ^ 2 / (4 * J * χ) = (η / (2 * √(J * χ))) ^ 2 := by
    rw [div_pow, mul_pow, hs2]; ring_nf
  rw [e, sq_lt_sq₀ (by positivity) (by positivity), div_lt_div_iff₀ (by positivity) hL,
    lt_div_iff₀ hη]
  constructor <;> intro h <;> nlinarith

theorem transit_crossover {χ η J L : ℝ} (hχ : 0 < χ) (hη : 0 < η) (hJ : 0 < J) (hL : 0 < L) :
    L / √(J / χ) < η / J * L ^ 2 ↔ √(J * χ) / η < L := by
  have hs : 0 < √(J / χ) := Real.sqrt_pos.2 (by positivity)
  have e : √(J * χ) = J / √(J / χ) := by
    rw [eq_div_iff hs.ne', ← Real.sqrt_mul (by positivity)]
    rw [show J * χ * (J / χ) = J ^ 2 by field_simp, Real.sqrt_sq hJ.le]
  rw [e, div_lt_iff₀ hs, div_lt_iff₀ hη, div_lt_iff₀ hs, div_mul_eq_mul_div,
    div_mul_eq_mul_div, lt_div_iff₀ hJ]
  constructor <;> intro h
  · have : L * J < L * (η * L * √(J / χ)) := by nlinarith
    have := lt_of_mul_lt_mul_left this hL.le
    nlinarith
  · have := mul_lt_mul_of_pos_left h hL
    nlinarith

/-! Jury criterion and leapfrog -/
theorem jury_lt {p q : ℝ} :
    (∀ z : ℂ, z ^ 2 - p * z + q = 0 → ‖z‖ < 1) ↔ |p| < 1 + q ∧ q < 1 := by
  have ns : ∀ z : ℂ, ‖z‖ < 1 ↔ z.re ^ 2 + z.im ^ 2 < 1 := by
    intro z
    rw [← Complex.normSq_add_mul_I, Complex.re_add_im, Complex.normSq_eq_norm_sq]
    constructor <;> intro h <;> nlinarith [norm_nonneg z]
  constructor
  · intro H
    by_cases hd : 0 ≤ p ^ 2 - 4 * q
    · set r := √(p ^ 2 - 4 * q) with hr
      have hr0 : 0 ≤ r := Real.sqrt_nonneg _
      have hr2 : r ^ 2 = p ^ 2 - 4 * q := Real.sq_sqrt hd
      have h1 := H (((p + r) / 2 : ℝ) : ℂ) (by
        norm_cast; nlinarith)
      have h2 := H (((p - r) / 2 : ℝ) : ℂ) (by
        norm_cast; nlinarith)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt] at h1 h2
      constructor
      · rw [abs_lt]; constructor <;> nlinarith
      · nlinarith
    · push Not at hd
      set r := √(4 * q - p ^ 2) with hr
      have hr2 : r ^ 2 = 4 * q - p ^ 2 := Real.sq_sqrt (by linarith)
      have h1 := H ⟨p / 2, r / 2⟩ (by
        apply Complex.ext <;> simp [pow_two] <;> nlinarith)
      rw [ns] at h1
      simp only at h1
      have hq : q < 1 := by nlinarith
      refine ⟨?_, hq⟩
      have : p ^ 2 < (1 + q) ^ 2 := by nlinarith [sq_nonneg (1 - q)]
      exact abs_lt_of_sq_lt_sq this (by nlinarith [sq_nonneg p])
  · rintro ⟨h1, h2⟩ z hz
    rw [abs_lt] at h1
    have hz' : ((1 : ℝ) : ℂ) * z ^ 2 + ((-p : ℝ) : ℂ) * z + (q : ℂ) = 0 := by
      push_cast; linear_combination hz
    obtain ⟨e1, e2⟩ := quad_root_parts hz'
    rw [ns]
    rcases mul_eq_zero.1 e2 with h0 | h0
    · rw [h0] at e1 ⊢
      have hx : z.re < 1 := by
        by_contra hc; push Not at hc
        nlinarith
      have hx' : -1 < z.re := by
        by_contra hc; push Not at hc
        nlinarith
      nlinarith
    · have : p = 2 * z.re := by linarith
      subst this
      nlinarith

/-- Damped centred leapfrog. `a = eta dt / (2 chi)`, `x = dt^2 (J/chi) lam`. -/
theorem leapfrog_damped_iff {a x : ℝ} (ha : 0 < a) :
    (∀ z : ℂ, (1 + a : ℂ) * z ^ 2 - (2 - x) * z + (1 - a) = 0 → ‖z‖ < 1)
      ↔ 0 < x ∧ x < 4 := by
  have h1 : 0 < 1 + a := by linarith
  have hc : (1 + a : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have e : (∀ z : ℂ, (1 + a : ℂ) * z ^ 2 - (2 - x) * z + (1 - a) = 0 → ‖z‖ < 1) ↔
      (∀ z : ℂ, z ^ 2 - (((2 - x) / (1 + a) : ℝ) : ℂ) * z + (((1 - a) / (1 + a) : ℝ) : ℂ) = 0
        → ‖z‖ < 1) := by
    refine forall_congr' fun z => imp_congr_left ?_
    push_cast
    constructor <;> intro h
    · have : (1 + a : ℂ) * (z ^ 2 - (2 - x) / (1 + a) * z + (1 - a) / (1 + a)) = 0 := by
        field_simp; linear_combination h
      exact (mul_eq_zero.1 this).resolve_left hc
    · have : (1 + a : ℂ) * (z ^ 2 - (2 - x) / (1 + a) * z + (1 - a) / (1 + a)) = 0 := by
        rw [h, mul_zero]
      field_simp at this; linear_combination this
  rw [e, jury_lt, abs_lt]
  have e1 : 1 + (1 - a) / (1 + a) = 2 / (1 + a) := by field_simp; ring
  rw [e1, div_lt_div_iff_of_pos_right h1, ← neg_div, div_lt_div_iff_of_pos_right h1,
    div_lt_one h1]
  constructor
  · rintro ⟨⟨h2, h3⟩, _⟩; constructor <;> linarith
  · rintro ⟨h2, h3⟩; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith

/-- Undamped leapfrog: every root has modulus one iff `0 <= x <= 4`. -/
theorem leapfrog_unimodular_iff {x : ℝ} :
    (∀ z : ℂ, z ^ 2 - (2 - x) * z + 1 = 0 → ‖z‖ = 1) ↔ 0 ≤ x ∧ x ≤ 4 := by
  constructor
  · intro H
    by_contra hx
    have hd : 0 < (2 - x) ^ 2 - 4 := by
      rw [not_and_or] at hx
      rcases hx with h | h <;> push Not at h <;> nlinarith
    set r := √((2 - x) ^ 2 - 4) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 hd
    have hr2 : r ^ 2 = (2 - x) ^ 2 - 4 := Real.sq_sqrt hd.le
    have h1 := H (((2 - x + r) / 2 : ℝ) : ℂ) (by
      push_cast
      have : (r : ℂ) ^ 2 = (2 - x) ^ 2 - 4 := by exact_mod_cast hr2
      linear_combination this / 4)
    have h2 := H (((2 - x - r) / 2 : ℝ) : ℂ) (by
      push_cast
      have : (r : ℂ) ^ 2 = (2 - x) ^ 2 - 4 := by exact_mod_cast hr2
      linear_combination this / 4)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_eq one_pos.le] at h1 h2
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> nlinarith
  · rintro ⟨h0, h4⟩ z hz
    have hz' : ((1 : ℝ) : ℂ) * z ^ 2 + ((-(2 - x) : ℝ) : ℂ) * z + ((1 : ℝ) : ℂ) = 0 := by
      push_cast; linear_combination hz
    obtain ⟨e1, e2⟩ := quad_root_parts hz'
    have hn : z.re ^ 2 + z.im ^ 2 = 1 := by
      rcases mul_eq_zero.1 e2 with h | h
      · rw [h] at e1 ⊢
        have hsq : (z.re - (2 - x) / 2) ^ 2 = ((2 - x) ^ 2 - 4) / 4 := by nlinarith
        have : (z.re - (2 - x) / 2) ^ 2 = 0 := by nlinarith [sq_nonneg (z.re - (2 - x) / 2)]
        have hz1 : z.re = (2 - x) / 2 := by
          have := pow_eq_zero_iff (two_ne_zero) |>.1 this
          linarith
        nlinarith
      · nlinarith
    have : ‖z‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) two_ne_zero).1 this

/-- Resonance at both ends of the undamped interval: linear growth. -/
theorem leapfrog_endpoint_growth :
    (∀ n : ℕ, ((n : ℝ) + 2) * (-1) ^ (n + 2) - (2 - 4) * ((n + 1) * (-1) ^ (n + 1))
        + n * (-1) ^ n = 0) ∧
      ∀ B : ℝ, ∃ n : ℕ, B < |(n : ℝ) * (-1) ^ n| := by
  constructor
  · intro n; ring
  · intro B
    obtain ⟨n, hn⟩ := exists_nat_gt B
    refine ⟨n, ?_⟩
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
    exact lt_of_lt_of_le hn (le_abs_self _)

/-- One-sided (explicit) friction: `b = eta dt / chi`. -/
theorem explicit_friction_iff {b x : ℝ} :
    (∀ z : ℂ, z ^ 2 - ((2 - b - x : ℝ) : ℂ) * z + ((1 - b : ℝ) : ℂ) = 0 → ‖z‖ < 1)
      ↔ 0 < b ∧ 0 < x ∧ x < 4 - 2 * b := by
  rw [jury_lt, abs_lt]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨h1, h2, h3⟩; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> linarith

/-- Mode reduction on a finite graph. -/
theorem leapfrog_mode {n : Type*} [Fintype n] (L : Matrix n n ℂ) {u : n → ℂ} (hu : u ≠ 0)
    {lam : ℂ} (hL : L.mulVec u = lam • u) (a c : ℂ) {z : ℂ} :
    (∀ k : ℕ, (1 + a) • (z ^ (k + 2) • u) - (2 : ℂ) • (z ^ (k + 1) • u)
        + (1 - a) • (z ^ k • u) + c • L.mulVec (z ^ (k + 1) • u) = 0)
      ↔ (1 + a) * z ^ 2 - (2 - c * lam) * z + (1 - a) = 0 := by
  have key : ∀ k : ℕ, (1 + a) • (z ^ (k + 2) • u) - (2 : ℂ) • (z ^ (k + 1) • u)
        + (1 - a) • (z ^ k • u) + c • L.mulVec (z ^ (k + 1) • u)
      = (z ^ k * ((1 + a) * z ^ 2 - (2 - c * lam) * z + (1 - a))) • u := by
    intro k
    rw [Matrix.mulVec_smul, hL]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  constructor
  · intro h
    have h0 := h 0
    rw [key, smul_eq_zero] at h0
    simpa using h0.resolve_right hu
  · intro h k
    rw [key, h, mul_zero, zero_smul]

theorem exists_complex_sqrt (D : ℂ) : ∃ w : ℂ, w ^ 2 = D := by
  refine ⟨(√‖D‖ : ℝ) * Complex.exp ((D.arg / 2 : ℝ) * Complex.I), ?_⟩
  rw [mul_pow, ← Complex.exp_nat_mul]
  have h1 : ((√‖D‖ : ℝ) : ℂ) ^ 2 = (‖D‖ : ℂ) := by
    exact_mod_cast Real.sq_sqrt (norm_nonneg D)
  have h2 : ((2 : ℕ) : ℂ) * (((D.arg / 2 : ℝ) : ℂ) * Complex.I) = D.arg * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.norm_mul_exp_arg_mul_I]

/-- Directed couplings: a complex Laplacian eigenvalue `p + i q`. -/
theorem complex_mode_stable_iff {b p q : ℝ} (hb : 0 < b) :
    (∀ z : ℂ, z ^ 2 + b * z + (⟨p, q⟩ : ℂ) = 0 → z.re < 0) ↔ q ^ 2 < b ^ 2 * p := by
  constructor
  · intro H
    obtain ⟨w, hw⟩ := exists_complex_sqrt ((b : ℂ) ^ 2 / 4 - ⟨p, q⟩)
    have h1 := H (-(b / 2) + w) (by linear_combination hw)
    have h2 := H (-(b / 2) - w) (by linear_combination hw)
    have r1 := congrArg Complex.re hw
    have r2 := congrArg Complex.im hw
    have c1 : ((b : ℂ) ^ 2 / 4).re = b ^ 2 / 4 := by norm_cast
    have c2 : ((b : ℂ) ^ 2 / 4).im = 0 := by
      rw [show ((b : ℂ) ^ 2 / 4) = ((b ^ 2 / 4 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_im]
    have c3 : ((b : ℂ) / 2).re = b / 2 := by
      rw [show ((b : ℂ) / 2) = ((b / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    rw [Complex.sub_re, c1] at r1
    rw [Complex.sub_im, c2] at r2
    simp only [pow_two, Complex.mul_re, Complex.mul_im] at r1 r2
    simp only [Complex.add_re, Complex.sub_re, Complex.neg_re, c3] at h1 h2
    have hu : 0 < b ^ 2 - 4 * w.re ^ 2 := by nlinarith
    have hp : p = b ^ 2 / 4 - w.re ^ 2 + w.im ^ 2 := by nlinarith
    have hq : q = -(2 * w.re * w.im) := by linarith
    have hv : 0 < b ^ 2 / 4 + w.im ^ 2 := by positivity
    have := mul_pos hu hv
    rw [hp, hq]; nlinarith
  · intro h z hz
    have r1 := congrArg Complex.re hz
    have r2 := congrArg Complex.im hz
    simp [pow_two] at r1 r2
    by_contra hx
    push Not at hx
    have hp : p = z.im ^ 2 - z.re ^ 2 - b * z.re := by nlinarith
    have hq : q = -(z.im * (2 * z.re + b)) := by nlinarith
    rw [hp, hq] at h
    have h1 : 0 ≤ z.im ^ 2 * (4 * z.re ^ 2 + 4 * z.re * b) := by positivity
    have h2 : 0 ≤ b ^ 2 * (z.re ^ 2 + b * z.re) := by positivity
    nlinarith

/-- Undamped inertia on a directed graph: any non-real eigenvalue grows. -/
theorem complex_mode_undamped_unstable {p q : ℝ} (hq : q ≠ 0) :
    ∃ z : ℂ, z ^ 2 + (⟨p, q⟩ : ℂ) = 0 ∧ 0 < z.re := by
  obtain ⟨w, hw⟩ := exists_complex_sqrt (-⟨p, q⟩)
  have hr := congrArg Complex.im hw
  simp [pow_two] at hr
  have h0 : w.re ≠ 0 := by
    intro h; rw [h] at hr; exact hq (by linarith)
  rcases lt_or_gt_of_ne h0 with h | h
  · exact ⟨-w, by linear_combination hw, by simpa using h⟩
  · exact ⟨w, by linear_combination hw, h⟩
end AvianSync
