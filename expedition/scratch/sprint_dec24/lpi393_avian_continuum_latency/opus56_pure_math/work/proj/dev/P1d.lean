import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.IntermediateValue
namespace AvianSync
open Complex (I)

/-- Characteristic function of `chi x'' + eta x' + K x(t - tau) = 0`, `K = J lam`. -/
noncomputable def delayChar (χ η K τ : ℝ) (z : ℂ) : ℂ :=
  χ * z ^ 2 + η * z + K * Complex.exp (-(τ * z))

/-- Crossing frequency. -/
noncomputable def omegaC (χ η K : ℝ) : ℝ :=
  √((√(η ^ 4 + 4 * χ ^ 2 * K ^ 2) - η ^ 2) / (2 * χ ^ 2))

/-- Critical delay. -/
noncomputable def tauCrit (χ η K : ℝ) : ℝ :=
  Real.arctan (η / (χ * omegaC χ η K)) / omegaC χ η K

variable {χ η K τ : ℝ}

theorem omegaC_spec (hχ : 0 < χ) (hK : 0 < K) :
    0 < omegaC χ η K ∧
      χ ^ 2 * omegaC χ η K ^ 4 + η ^ 2 * omegaC χ η K ^ 2 = K ^ 2 := by
  set r := √(η ^ 4 + 4 * χ ^ 2 * K ^ 2) with hr
  have hr2 : r ^ 2 = η ^ 4 + 4 * χ ^ 2 * K ^ 2 := Real.sq_sqrt (by positivity)
  have hlt : η ^ 2 < r := by
    rw [hr]; apply Real.lt_sqrt_of_sq_lt
    have : 0 < χ ^ 2 * K ^ 2 := by positivity
    nlinarith
  have hpos : 0 < (r - η ^ 2) / (2 * χ ^ 2) := div_pos (by linarith) (by positivity)
  have h2 : omegaC χ η K ^ 2 = (r - η ^ 2) / (2 * χ ^ 2) := Real.sq_sqrt hpos.le
  refine ⟨Real.sqrt_pos.2 hpos, ?_⟩
  have h4 : omegaC χ η K ^ 4 = ((r - η ^ 2) / (2 * χ ^ 2)) ^ 2 := by rw [← h2]; ring
  rw [h4, h2]
  field_simp
  nlinarith

/-- Real and imaginary parts. -/
theorem delayChar_parts {x y : ℝ} (h : delayChar χ η K τ ⟨x, y⟩ = 0) :
    χ * (x ^ 2 - y ^ 2) + η * x + K * Real.exp (-(τ * x)) * Real.cos (τ * y) = 0 ∧
      2 * χ * x * y + η * y = K * Real.exp (-(τ * x)) * Real.sin (τ * y) := by
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [delayChar, pow_two, Complex.exp_re, Complex.exp_im] at h1 h2
  constructor <;> nlinarith

theorem delayChar_of_parts {x y : ℝ}
    (h1 : χ * (x ^ 2 - y ^ 2) + η * x + K * Real.exp (-(τ * x)) * Real.cos (τ * y) = 0)
    (h2 : 2 * χ * x * y + η * y = K * Real.exp (-(τ * x)) * Real.sin (τ * y)) :
    delayChar χ η K τ ⟨x, y⟩ = 0 := by
  apply Complex.ext <;> simp [delayChar, pow_two, Complex.exp_re, Complex.exp_im] <;> nlinarith

theorem tauCrit_nonneg (hχ : 0 < χ) (hη : 0 ≤ η) (hK : 0 < K) : 0 ≤ tauCrit χ η K := by
  have hw := (omegaC_spec (η := η) hχ hK).1
  exact div_nonneg (Real.arctan_nonneg.2 (by positivity)) hw.le

theorem tauCrit_undamped : tauCrit χ 0 K = 0 := by simp [tauCrit]

/-- At the critical delay a conjugate pair sits on the imaginary axis. -/
theorem delay_crossing (hχ : 0 < χ) (hK : 0 < K) :
    delayChar χ η K (tauCrit χ η K) ⟨0, omegaC χ η K⟩ = 0 := by
  obtain ⟨hw, h4⟩ := omegaC_spec (η := η) hχ hK
  set w := omegaC χ η K with hwdef
  have hτ : tauCrit χ η K * w = Real.arctan (η / (χ * w)) := by
    rw [tauCrit, ← hwdef]; field_simp
  have hroot : √(1 + (η / (χ * w)) ^ 2) = K / (χ * w ^ 2) := by
    rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)]
    field_simp; nlinarith
  refine delayChar_of_parts ?_ ?_
  · rw [hτ, Real.cos_arctan, hroot]; simp; field_simp; ring
  · rw [hτ, Real.sin_arctan, hroot]; simp; field_simp

/-- A root in the closed right half-plane oscillates no faster than `omegaC`. -/
theorem delay_root_im_le (hχ : 0 < χ) (hη : 0 ≤ η) (hK : 0 < K) (hτ0 : 0 ≤ τ) {x y : ℝ}
    (hx : 0 ≤ x) (h : delayChar χ η K τ ⟨x, y⟩ = 0) : y ≤ omegaC χ η K := by
  obtain ⟨hw, h4⟩ := omegaC_spec (η := η) hχ hK
  set w := omegaC χ η K with hwdef
  obtain ⟨e1, e2⟩ := delayChar_parts h
  set E := K * Real.exp (-(τ * x)) with hE
  have hE0 : 0 < E := by positivity
  have hE1 : E ≤ K := by
    have : Real.exp (-(τ * x)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    nlinarith
  have hmod : (x ^ 2 + y ^ 2) * ((χ * x + η) ^ 2 + (χ * y) ^ 2) = E ^ 2 := by
    have c1 : E * Real.cos (τ * y) = -(χ * (x ^ 2 - y ^ 2) + η * x) := by linarith
    have c2 : E * Real.sin (τ * y) = 2 * χ * x * y + η * y := e2.symm
    calc _ = (E * Real.cos (τ * y)) ^ 2 + (E * Real.sin (τ * y)) ^ 2 := by rw [c1, c2]; ring
      _ = E ^ 2 * (Real.sin (τ * y) ^ 2 + Real.cos (τ * y) ^ 2) := by ring
      _ = E ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
  by_contra hc
  push Not at hc
  have h1 : w ^ 2 < y ^ 2 := pow_lt_pow_left₀ hc hw.le two_ne_zero
  have hχx : 0 ≤ χ * x := mul_nonneg hχ.le hx
  have h2 : y ^ 2 * (η ^ 2 + (χ * y) ^ 2)
      ≤ (x ^ 2 + y ^ 2) * ((χ * x + η) ^ 2 + (χ * y) ^ 2) := by
    have a1 : y ^ 2 ≤ x ^ 2 + y ^ 2 := by linarith [sq_nonneg x]
    have a2 : η ^ 2 ≤ (χ * x + η) ^ 2 := pow_le_pow_left₀ hη (by linarith) 2
    exact mul_le_mul a1 (by linarith) (by positivity) (by positivity)
  have h3 : E ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hE0.le hE1 2
  have h6 : (χ * w) ^ 2 < (χ * y) ^ 2 :=
    pow_lt_pow_left₀ (mul_lt_mul_of_pos_left hc hχ) (by positivity) two_ne_zero
  have h5 : w ^ 2 * (η ^ 2 + (χ * w) ^ 2) < y ^ 2 * (η ^ 2 + (χ * y) ^ 2) :=
    mul_lt_mul h1 (by linarith) (by positivity) (by positivity)
  have h7 : w ^ 2 * (η ^ 2 + (χ * w) ^ 2) = K ^ 2 := by rw [← h4]; ring
  linarith

theorem delay_quadrant_free (hχ : 0 < χ) (hη : 0 ≤ η) (hK : 0 < K) (hτ0 : 0 ≤ τ)
    (hτ : τ < tauCrit χ η K) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    delayChar χ η K τ ⟨x, y⟩ ≠ 0 := by
  intro h
  have hyw := delay_root_im_le hχ hη hK hτ0 hx h
  obtain ⟨hw, -⟩ := omegaC_spec (η := η) hχ hK
  have hτw : tauCrit χ η K * omegaC χ η K
      = Real.arctan (η / (χ * omegaC χ η K)) := by rw [tauCrit]; field_simp
  set w := omegaC χ η K with hwdef
  obtain ⟨e1, e2⟩ := delayChar_parts h
  set E := K * Real.exp (-(τ * x)) with hE
  have hE0 : 0 < E := by positivity
  have hηx : 0 ≤ η * x := mul_nonneg hη hx
  have hχx : 0 ≤ χ * x ^ 2 := by positivity
  rcases hy.eq_or_lt with h0 | hy
  · rw [← h0] at e1
    simp only [mul_zero, Real.cos_zero, mul_one] at e1
    linarith
  have hlt : τ * y < Real.arctan (η / (χ * w)) := by
    rw [← hτw]
    calc τ * y ≤ τ * w := mul_le_mul_of_nonneg_left hyw hτ0
      _ < tauCrit χ η K * w := mul_lt_mul_of_pos_right hτ hw
  have hge : 0 ≤ τ * y := by positivity
  have hhalf : τ * y < Real.pi / 2 := hlt.trans (Real.arctan_lt_pi_div_two _)
  have hcos : 0 < Real.cos (τ * y) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hhalf⟩
  have htan : Real.tan (τ * y) < η / (χ * w) := by
    have := Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [Real.pi_pos])
      (Real.arctan_lt_pi_div_two _) hlt
    rwa [Real.tan_arctan] at this
  rw [Real.tan_eq_sin_div_cos, div_lt_div_iff₀ hcos (by positivity)] at htan
  have h7 : E * Real.sin (τ * y) * (χ * w) < η * (E * Real.cos (τ * y)) := by
    have := mul_lt_mul_of_pos_left htan hE0
    calc _ = E * (Real.sin (τ * y) * (χ * w)) := by ring
      _ < E * (η * Real.cos (τ * y)) := this
      _ = _ := by ring
  have h8 : E * Real.cos (τ * y) ≤ χ * y ^ 2 := by linarith
  have h9 : η * y ≤ E * Real.sin (τ * y) := by
    rw [← e2]
    have : 0 ≤ 2 * χ * x * y := by positivity
    linarith
  have h10 : η * y * (χ * w) ≤ E * Real.sin (τ * y) * (χ * w) :=
    mul_le_mul_of_nonneg_right h9 (by positivity)
  have h11 : η * (E * Real.cos (τ * y)) ≤ η * (χ * y ^ 2) := mul_le_mul_of_nonneg_left h8 hη
  have h12 : η * (χ * y ^ 2) ≤ η * y * (χ * w) := by
    have h13 : η * χ * y * y ≤ η * χ * y * w := mul_le_mul_of_nonneg_left hyw (by positivity)
    calc _ = η * χ * y * y := by ring
      _ ≤ η * χ * y * w := h13
      _ = _ := by ring
  linarith

/-- Below the critical delay every root is in the open left half-plane. -/
theorem delay_stable_below (hχ : 0 < χ) (hη : 0 ≤ η) (hK : 0 < K) (hτ0 : 0 ≤ τ)
    (hτ : τ < tauCrit χ η K) {z : ℂ} (hz : delayChar χ η K τ z = 0) : z.re < 0 := by
  by_contra hx
  push Not at hx
  rcases le_total 0 z.im with hy | hy
  · exact delay_quadrant_free hχ hη hK hτ0 hτ hx hy (by simpa using hz)
  · refine delay_quadrant_free hχ hη hK hτ0 hτ hx (y := -z.im) (by linarith) ?_
    obtain ⟨e1, e2⟩ := delayChar_parts (x := z.re) (y := z.im) (by simpa using hz)
    refine delayChar_of_parts ?_ ?_
    · rw [mul_neg, Real.cos_neg]; linarith [e1]
    · rw [mul_neg τ, Real.sin_neg]; linarith [e2]

/-- Above the critical delay there is a root in the open right half-plane. -/
theorem delay_unstable_above (hχ : 0 < χ) (hη : 0 ≤ η) (hK : 0 < K)
    (hτ : tauCrit χ η K < τ) : ∃ z : ℂ, delayChar χ η K τ z = 0 ∧ 0 < z.re := by
  obtain ⟨hw, h4⟩ := omegaC_spec (η := η) hχ hK
  have hτ0 : 0 < τ := (tauCrit_nonneg hχ hη hK).trans_lt hτ
  set w := omegaC χ η K with hwdef
  have hτw : tauCrit χ η K * w = Real.arctan (η / (χ * w)) := by
    rw [tauCrit, ← hwdef]; field_simp
  -- squared modulus `u` of the candidate root with real part `x`
  let B : ℝ → ℝ := fun x => 2 * χ * η * x + η ^ 2
  let S : ℝ → ℝ := fun x => √(B x ^ 2 + 4 * χ ^ 2 * (K * Real.exp (-(τ * x))) ^ 2)
  let u : ℝ → ℝ := fun x => (S x - B x) / (2 * χ ^ 2)
  have hS2 : ∀ x, S x ^ 2 = B x ^ 2 + 4 * χ ^ 2 * (K * Real.exp (-(τ * x))) ^ 2 :=
    fun x => Real.sq_sqrt (by positivity)
  have hu : ∀ x, u x * (χ ^ 2 * u x + B x) = (K * Real.exp (-(τ * x))) ^ 2 := by
    intro x
    have := hS2 x
    simp only [u]; field_simp; nlinarith
  have hupos : ∀ x, 0 < u x := by
    intro x
    refine div_pos ?_ (by positivity)
    have h1 : 0 < 4 * χ ^ 2 * (K * Real.exp (-(τ * x))) ^ 2 := by positivity
    have h2 : 0 ≤ S x := Real.sqrt_nonneg _
    by_contra hc
    push Not at hc
    nlinarith [hS2 x]
  have hucont : Continuous u := by
    simp only [u, S, B]; fun_prop
  have hu0 : u 0 = w ^ 2 := by
    have e1 := hu 0
    simp only [B, mul_zero, zero_add, neg_zero, Real.exp_zero, mul_one] at e1
    have hp := hupos 0
    by_contra hne
    have : (u 0 - w ^ 2) * (χ ^ 2 * (u 0 + w ^ 2) + η ^ 2) = 0 := by linear_combination e1 - h4
    rcases mul_eq_zero.1 this with h | h
    · exact hne (by linarith)
    · have : 0 < χ ^ 2 * (u 0 + w ^ 2) + η ^ 2 := by positivity
      linarith
  -- a zero `X > 0` of `u x - x^2`
  obtain ⟨X, hX0, hX⟩ : ∃ X, 0 < X ∧ u X = X ^ 2 := by
    have hc : ContinuousOn (fun x => u x - x ^ 2) (Set.Icc 0 (K / χ + 1)) :=
      (hucont.sub (by fun_prop)).continuousOn
    have hb : (0 : ℝ) ≤ K / χ + 1 := by positivity
    have hend : u (K / χ + 1) - (K / χ + 1) ^ 2 ≤ 0 := by
      set x := K / χ + 1 with hx
      have hx0 : 0 ≤ x := hb
      have h1 := hu x
      have hB : 0 ≤ B x := by simp only [B]; positivity
      have hexp : Real.exp (-(τ * x)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
      have h2 : (K * Real.exp (-(τ * x))) ^ 2 ≤ K ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) 2
      have h3 : (χ * u x) ^ 2 ≤ K ^ 2 := by nlinarith [mul_nonneg (hupos x).le hB]
      have h4' : χ * u x ≤ K := (sq_le_sq₀ (mul_pos hχ (hupos x)).le hK.le).1 h3
      have h5 : u x ≤ K / χ := by rw [le_div_iff₀ hχ]; linarith
      have h6 : x ≤ x ^ 2 := by nlinarith [div_pos hK hχ]
      linarith
    obtain ⟨X, hXm, hX⟩ := intermediate_value_Icc' hb hc
      (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hend, by simpa using (hupos 0).le⟩)
    have hX' : u X = X ^ 2 := by simpa [sub_eq_zero] using hX
    refine ⟨X, lt_of_le_of_ne hXm.1 fun h => ?_, hX'⟩
    rw [← h] at hX'
    simp at hX'
    exact (hupos 0).ne' hX'
  -- before `X` the imaginary part is real
  have hge : ∀ x ∈ Set.Icc 0 X, x ^ 2 ≤ u x := by
    rintro x ⟨hx0, hxX⟩
    by_contra hc
    push Not at hc
    have h1 : u x < u X := by rw [hX]; exact hc.trans_le (pow_le_pow_left₀ hx0 hxX 2)
    have hB : B x ≤ B X := by
      simp only [B]
      have : 2 * χ * η * x ≤ 2 * χ * η * X := mul_le_mul_of_nonneg_left hxX (by positivity)
      linarith
    have hB0 : 0 ≤ B x := by simp only [B]; positivity
    have h2 : u x * (χ ^ 2 * u x + B x) < u X * (χ ^ 2 * u X + B X) := by
      have hχ2 : 0 < χ ^ 2 := by positivity
      have h3 : χ ^ 2 * u x + B x < χ ^ 2 * u X + B X := by nlinarith
      exact mul_lt_mul h1 h3.le (by have := hupos x; positivity) (hupos X).le
    rw [hu, hu] at h2
    have h3 : K * Real.exp (-(τ * X)) ≤ K * Real.exp (-(τ * x)) := by
      apply mul_le_mul_of_nonneg_left _ hK.le
      exact Real.exp_le_exp.2 (by nlinarith)
    have := pow_le_pow_left₀ (by positivity) h3 2
    linarith
  let y : ℝ → ℝ := fun x => √(u x - x ^ 2)
  have hycont : Continuous y := by
    simp only [y]; exact Real.continuous_sqrt.comp (hucont.sub (by fun_prop))
  have hy2 : ∀ x ∈ Set.Icc 0 X, x ^ 2 + y x ^ 2 = u x := by
    intro x hx
    have := Real.sq_sqrt (sub_nonneg.2 (hge x hx))
    simp only [y]; linarith
  have hy0 : y 0 = w := by
    simp only [y, hu0]; simp [Real.sqrt_sq hw.le]
  have hyX : y X = 0 := by simp only [y, hX]; simp
  let s : ℝ → ℂ := fun x => (x : ℂ) + (y x : ℂ) * I
  let r : ℝ → ℂ := fun x => ((χ * x + η : ℝ) : ℂ) + ((χ * y x : ℝ) : ℂ) * I
  have hscont : Continuous s := by simp only [s]; fun_prop
  have hrcont : Continuous r := by simp only [r]; fun_prop
  have hsre : ∀ x, (s x).re = x := fun x => by simp [s]
  have hsim : ∀ x, (s x).im = y x := fun x => by simp [s]
  have hrre : ∀ x, (r x).re = χ * x + η := fun x => by simp [r]
  have hrim : ∀ x, (r x).im = χ * y x := fun x => by simp [r]
  let Ψ : ℝ → ℝ := fun x => τ * y x + (s x).arg + (r x).arg
  have hΨc : ContinuousOn Ψ (Set.Icc 0 X) := by
    intro x hx
    apply ContinuousAt.continuousWithinAt
    have hslit : s x ∈ Complex.slitPlane ∧ r x ∈ Complex.slitPlane := by
      rcases hx.1.eq_or_lt with h | h
      · constructor <;> right
        · rw [hsim, ← h, hy0]; exact hw.ne'
        · rw [hrim, ← h, hy0]; positivity
      · constructor <;> left
        · rw [hsre]; exact h
        · rw [hrre]; positivity
    exact ((continuousAt_const.mul hycont.continuousAt).add
      ((Complex.continuousAt_arg hslit.1).comp hscont.continuousAt)).add
      ((Complex.continuousAt_arg hslit.2).comp hrcont.continuousAt)
  have hΨX : Ψ X = 0 := by
    have e1 : s X = ((X : ℝ) : ℂ) := by simp [s, hyX]
    have e2 : r X = ((χ * X + η : ℝ) : ℂ) := by simp only [r, hyX]; simp
    simp only [Ψ]
    rw [e1, e2, hyX, Complex.arg_ofReal_of_nonneg hX0.le,
      Complex.arg_ofReal_of_nonneg (by positivity)]
    simp
  have hΨ0 : Real.pi < Ψ 0 := by
    have e1 : (s 0).arg = Real.pi / 2 := by
      have : s 0 = (w : ℂ) * (Real.cos (Real.pi / 2) + Real.sin (Real.pi / 2) * I) := by
        simp [s, hy0]
      rw [this]
      have := Complex.arg_mul_cos_add_sin_mul_I hw (θ := Real.pi / 2)
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      push_cast at this ⊢
      exact this
    set φ := Real.arctan (η / (χ * w)) with hφ
    have hφ0 : 0 ≤ φ := Real.arctan_nonneg.2 (by positivity)
    have hφ1 : φ < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have e2 : (r 0).arg = Real.pi / 2 - φ := by
      have hR : 0 < χ * w * √(1 + (η / (χ * w)) ^ 2) := by positivity
      have hc : (r 0) = ((χ * w * √(1 + (η / (χ * w)) ^ 2) : ℝ) : ℂ)
          * (Complex.cos ((Real.pi / 2 - φ : ℝ) : ℂ)
            + Complex.sin ((Real.pi / 2 - φ : ℝ) : ℂ) * I) := by
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two_sub,
          Real.sin_pi_div_two_sub, hφ, Real.sin_arctan, Real.cos_arctan]
        have hne : √(1 + (η / (χ * w)) ^ 2) ≠ 0 := by positivity
        have a1 : χ * w * √(1 + (η / (χ * w)) ^ 2)
            * (η / (χ * w) / √(1 + (η / (χ * w)) ^ 2)) = η := by field_simp
        have a2 : χ * w * √(1 + (η / (χ * w)) ^ 2)
            * (1 / √(1 + (η / (χ * w)) ^ 2)) = χ * w := by field_simp
        rw [mul_add, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul, a1, a2]
        simp only [r, hy0, mul_zero, zero_add]
      rw [hc]
      exact Complex.arg_mul_cos_add_sin_mul_I hR
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have : tauCrit χ η K * w < τ * w := mul_lt_mul_of_pos_right hτ hw
    simp only [Ψ]
    rw [e1, e2, hy0]
    linarith
  obtain ⟨x, hx, hΨx⟩ := intermediate_value_Icc' hX0.le hΨc
    (show Real.pi ∈ Set.Icc _ _ from ⟨by rw [hΨX]; exact Real.pi_pos.le, hΨ0.le⟩)
  have hx0 : 0 < x := lt_of_le_of_ne hx.1 fun h => by
    rw [← h] at hΨx; exact hΨ0.ne' hΨx
  refine ⟨s x, ?_, by rw [hsre]; exact hx0⟩
  have hnorm : ‖s x‖ * ‖r x‖ = K * Real.exp (-(τ * x)) := by
    have n1 : ‖s x‖ ^ 2 = u x := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hsre, hsim, ← hy2 x hx]; ring
    have n2 : ‖r x‖ ^ 2 = χ ^ 2 * u x + B x := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hrre, hrim, ← hy2 x hx]
      simp only [B]; ring
    have : (‖s x‖ * ‖r x‖) ^ 2 = (K * Real.exp (-(τ * x))) ^ 2 := by
      rw [mul_pow, n1, n2, hu]
    exact (pow_left_inj₀ (by positivity) (by positivity) two_ne_zero).1 this
  have hprod : s x * r x
      = ((K * Real.exp (-(τ * x)) : ℝ) : ℂ) * -Complex.exp (-((τ * y x : ℝ) : ℂ) * I) := by
    have harg : (((s x).arg : ℝ) : ℂ) * I + (((r x).arg : ℝ) : ℂ) * I
        = (Real.pi : ℂ) * I + -((τ * y x : ℝ) : ℂ) * I := by
      have : (s x).arg + (r x).arg = Real.pi - τ * y x := by
        have := hΨx; simp only [Ψ] at this; linarith
      rw [← add_mul, ← Complex.ofReal_add, this]; push_cast; ring
    calc s x * r x = (‖s x‖ * Complex.exp ((s x).arg * I))
            * (‖r x‖ * Complex.exp ((r x).arg * I)) := by
          rw [Complex.norm_mul_exp_arg_mul_I, Complex.norm_mul_exp_arg_mul_I]
      _ = ((‖s x‖ * ‖r x‖ : ℝ) : ℂ)
            * Complex.exp ((s x).arg * I + (r x).arg * I) := by
          rw [Complex.exp_add]; push_cast; ring
      _ = _ := by rw [hnorm, harg, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hchar : delayChar χ η K τ (s x)
      = s x * r x + ((K * Real.exp (-(τ * x)) : ℝ) : ℂ)
        * Complex.exp (-((τ * y x : ℝ) : ℂ) * I) := by
    have hr' : r x = χ * s x + η := by simp only [r, s]; push_cast; ring
    have he : Complex.exp (-(τ * s x))
        = ((Real.exp (-(τ * x)) : ℝ) : ℂ) * Complex.exp (-((τ * y x : ℝ) : ℂ) * I) := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      congr 1; simp only [s]; push_cast; ring
    rw [delayChar, he, hr']; push_cast; ring
  rw [hchar, hprod]; ring

/-- Exact stability threshold in the delay, boundary included. -/
theorem delay_threshold (hχ : 0 < χ) (hη : 0 ≤ η) (hK : 0 < K) (hτ0 : 0 ≤ τ) :
    (∀ z, delayChar χ η K τ z = 0 → z.re < 0) ↔ τ < tauCrit χ η K := by
  constructor
  · intro H
    by_contra hc
    rcases (not_lt.1 hc).eq_or_lt with h | h
    · have h1 := H _ (h ▸ delay_crossing (η := η) hχ hK)
      exact lt_irrefl _ h1
    · obtain ⟨z, hz, hp⟩ := delay_unstable_above hχ hη hK h
      exact absurd (H z hz) (not_lt.2 hp.le)
  · intro h z hz
    exact delay_stable_below hχ hη hK hτ0 h hz

/-- Zero friction: every positive delay destabilises every positive mode. -/
theorem undamped_delay_unstable (hχ : 0 < χ) (hK : 0 < K) (hτ : 0 < τ) :
    ∃ z : ℂ, delayChar χ 0 K τ z = 0 ∧ 0 < z.re :=
  delay_unstable_above hχ le_rfl hK (by rwa [tauCrit_undamped])
end AvianSync
