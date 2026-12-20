import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
Round 2 (Opus) prototype: trig-free core of Lemma 3 (Erdős #811, even m).
* `dagger_sq`: polynomial identity replacing the half-angle proof of (†); valid for every point (C,S) on the unit circle.
* `dagger`   : G ≤ 2·√(1-S)·|Q| for 0 ≤ S ≤ 1.
* `weight_majorant`: 4/3 - (7/9)·Re z - (1/9)·Re z² ≥ 2S  (Re z = 1-2S², Re z² = 2(Re z)²-1).
* `final_3b_eps0/eps1`, `final_3a_eps0/eps1`: the cleared-denominator final inequalities.
No trigonometry, no π.
-/

namespace Erdos811R2

/-- Exact identity: `4(1-S)|Q|² - G² = 4S(1-S)(|u|²-|v|² + 2(C·Im(u v̄) + S·Re(u v̄)))²` on `C²+S²=1`,
with `z = (C+iS)²`, `G = |u+v|² + |v+zu|² - 2S(|u|²+|v|²)`, `Q = u² + 2uv + z̄ v²`. -/
theorem dagger_sq (u1 u2 v1 v2 C S : ℝ) (hCS : C ^ 2 + S ^ 2 = 1) :
    let z1 := C ^ 2 - S ^ 2
    let z2 := 2 * C * S
    let G := (u1 + v1) ^ 2 + (u2 + v2) ^ 2 + (v1 + z1 * u1 - z2 * u2) ^ 2 + (v2 + z1 * u2 + z2 * u1) ^ 2
      - 2 * S * (u1 ^ 2 + u2 ^ 2 + v1 ^ 2 + v2 ^ 2)
    let p1 := v1 ^ 2 - v2 ^ 2
    let p2 := 2 * v1 * v2
    let Q1 := u1 ^ 2 - u2 ^ 2 + 2 * (u1 * v1 - u2 * v2) + z1 * p1 + z2 * p2
    let Q2 := 2 * u1 * u2 + 2 * (u1 * v2 + u2 * v1) + z1 * p2 - z2 * p1
    4 * (1 - S) * (Q1 ^ 2 + Q2 ^ 2) - G ^ 2
      = 4 * S * (1 - S) * (u1 ^ 2 + u2 ^ 2 - v1 ^ 2 - v2 ^ 2
          + 2 * (C * (u2 * v1 - u1 * v2) + S * (u1 * v1 + u2 * v2))) ^ 2 := by
  intro z1 z2 G p1 p2 Q1 Q2
  simp only [z1, z2, G, p1, p2, Q1, Q2]
  linear_combination ((4)*v2^4 + (-4)*v2^4*S + (4)*v2^4*S^2 + (-4)*v2^4*S^3 + (4)*v2^4*C^2 + (-4)*v2^4*C^2*S + (8)*v1^2*v2^2 + (-8)*v1^2*v2^2*S + (8)*v1^2*v2^2*S^2 + (-8)*v1^2*v2^2*S^3 + (8)*v1^2*v2^2*C^2 + (-8)*v1^2*v2^2*C^2*S + (4)*v1^4 + (-4)*v1^4*S + (4)*v1^4*S^2 + (-4)*v1^4*S^3 + (4)*v1^4*C^2 + (-4)*v1^4*C^2*S + (8)*u2*v2^3 + (-8)*u2*v2^3*S + (8)*u2*v1^2*v2 + (-8)*u2*v1^2*v2*S + (-8)*u2^2*v2^2 + (-4)*u2^2*v2^2*S + (8)*u2^2*v2^2*S^2 + (4)*u2^2*v2^2*S^3 + (-8)*u2^2*v2^2*C^2 + (4)*u2^2*v2^2*C^2*S + (16)*u2^2*v1*v2*C*S + (-12)*u2^2*v1^2 + (-4)*u2^2*v1^2*S + (-4)*u2^2*v1^2*S^2 + (4)*u2^2*v1^2*S^3 + (-4)*u2^2*v1^2*C^2 + (4)*u2^2*v1^2*C^2*S + (-12)*u2^3*v2 + (8)*u2^3*v2*S + (4)*u2^3*v2*S^4 + (-8)*u2^3*v2*C^2 + (-4)*u2^3*v2*C^4 + (8)*u2^3*v1*C*S + (8)*u2^3*v1*C*S^3 + (8)*u2^3*v1*C^3*S + (-3)*u2^4 + (4)*u2^4*S + (-3)*u2^4*S^2 + (4)*u2^4*S^3 + (-1)*u2^4*S^4 + (-1)*u2^4*S^6 + (-3)*u2^4*C^2 + (4)*u2^4*C^2*S + (-2)*u2^4*C^2*S^2 + (-3)*u2^4*C^2*S^4 + (-1)*u2^4*C^4 + (-3)*u2^4*C^4*S^2 + (-1)*u2^4*C^6 + (8)*u1*v1*v2^2 + (-8)*u1*v1*v2^2*S + (8)*u1*v1^3 + (-8)*u1*v1^3*S + (-16)*u1*u2*v2^2*C*S + (8)*u1*u2*v1*v2 + (24)*u1*u2*v1*v2*S^2 + (-8)*u1*u2*v1*v2*C^2 + (16)*u1*u2*v1^2*C*S + (-8)*u1*u2^2*v2*C*S + (-8)*u1*u2^2*v2*C*S^3 + (-8)*u1*u2^2*v2*C^3*S + (-12)*u1*u2^2*v1 + (8)*u1*u2^2*v1*S + (4)*u1*u2^2*v1*S^4 + (-8)*u1*u2^2*v1*C^2 + (-4)*u1*u2^2*v1*C^4 + (-12)*u1^2*v2^2 + (-4)*u1^2*v2^2*S + (-4)*u1^2*v2^2*S^2 + (4)*u1^2*v2^2*S^3 + (-4)*u1^2*v2^2*C^2 + (4)*u1^2*v2^2*C^2*S + (-16)*u1^2*v1*v2*C*S + (-8)*u1^2*v1^2 + (-4)*u1^2*v1^2*S + (8)*u1^2*v1^2*S^2 + (4)*u1^2*v1^2*S^3 + (-8)*u1^2*v1^2*C^2 + (4)*u1^2*v1^2*C^2*S + (-12)*u1^2*u2*v2 + (8)*u1^2*u2*v2*S + (4)*u1^2*u2*v2*S^4 + (-8)*u1^2*u2*v2*C^2 + (-4)*u1^2*u2*v2*C^4 + (8)*u1^2*u2*v1*C*S + (8)*u1^2*u2*v1*C*S^3 + (8)*u1^2*u2*v1*C^3*S + (-6)*u1^2*u2^2 + (8)*u1^2*u2^2*S + (-6)*u1^2*u2^2*S^2 + (8)*u1^2*u2^2*S^3 + (-2)*u1^2*u2^2*S^4 + (-2)*u1^2*u2^2*S^6 + (-6)*u1^2*u2^2*C^2 + (8)*u1^2*u2^2*C^2*S + (-4)*u1^2*u2^2*C^2*S^2 + (-6)*u1^2*u2^2*C^2*S^4 + (-2)*u1^2*u2^2*C^4 + (-6)*u1^2*u2^2*C^4*S^2 + (-2)*u1^2*u2^2*C^6 + (-8)*u1^3*v2*C*S + (-8)*u1^3*v2*C*S^3 + (-8)*u1^3*v2*C^3*S + (-12)*u1^3*v1 + (8)*u1^3*v1*S + (4)*u1^3*v1*S^4 + (-8)*u1^3*v1*C^2 + (-4)*u1^3*v1*C^4 + (-3)*u1^4 + (4)*u1^4*S + (-3)*u1^4*S^2 + (4)*u1^4*S^3 + (-1)*u1^4*S^4 + (-1)*u1^4*S^6 + (-3)*u1^4*C^2 + (4)*u1^4*C^2*S + (-2)*u1^4*C^2*S^2 + (-3)*u1^4*C^2*S^4 + (-1)*u1^4*C^4 + (-3)*u1^4*C^4*S^2 + (-1)*u1^4*C^6) * hCS

/-- (†) in trig-free form: for `0 ≤ S ≤ 1`, `G ≤ 2√(1-S)·|Q|`. -/
theorem dagger (G Qabs2 S R : ℝ) (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hQ : 0 ≤ Qabs2)
    (hid : 4 * (1 - S) * Qabs2 - G ^ 2 = 4 * S * (1 - S) * R ^ 2) :
    G ≤ 2 * Real.sqrt (1 - S) * Real.sqrt Qabs2 := by
  have h1 : G ^ 2 ≤ 4 * (1 - S) * Qabs2 := by nlinarith [sq_nonneg R, mul_nonneg hS0 (sub_nonneg.2 hS1)]
  have h2 : (2 * Real.sqrt (1 - S) * Real.sqrt Qabs2) ^ 2 = 4 * (1 - S) * Qabs2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (sub_nonneg.2 hS1), Real.sq_sqrt hQ]; ring
  have h3 : 0 ≤ 2 * Real.sqrt (1 - S) * Real.sqrt Qabs2 := by positivity
  by_contra h
  nlinarith [mul_self_lt_mul_self h3 (not_le.mp h)]

/-- Weight majorant, exact factorisation. -/
theorem weight_factor (S : ℝ) :
    (4 / 3 - 7 / 9 * (1 - 2 * S ^ 2) - 1 / 9 * (2 * (1 - 2 * S ^ 2) ^ 2 - 1)) - 2 * S
      = 2 / 9 * (2 * S - 1) ^ 2 * (S + 2) * (1 - S) := by ring

theorem weight_majorant (S : ℝ) (h0 : 0 ≤ S) (h1 : S ≤ 1) :
    2 * S ≤ 4 / 3 - 7 / 9 * (1 - 2 * S ^ 2) - 1 / 9 * (2 * (1 - 2 * S ^ 2) ^ 2 - 1) := by
  have := weight_factor S
  have : 0 ≤ 2 / 9 * (2 * S - 1) ^ 2 * (S + 2) * (1 - S) := by
    apply mul_nonneg; apply mul_nonneg; positivity; linarith; linarith
  linarith

/-- `μ² = 4(1-S) ≤ 4(1-S²) = 2(1 + Re z)` (the trig-free replacement for `Σ sin = cot`). -/
theorem mu_sq_bound (S : ℝ) (h0 : 0 ≤ S) (h1 : S ≤ 1) : 4 * (1 - S) ≤ 2 * (1 + (1 - 2 * S ^ 2)) := by
  nlinarith

/-! Final inequalities (cleared denominators; see ROUND2_OPUS.md §4.3).  s1 = 1 uses α = 4/3, s1 = m/2 uses α = 1;
both use β = 2 - 4/m.  `q = q0 + k`. -/
theorem final_3b_eps0 (q : ℝ) (hq : 16 ≤ q) :
    9 * (q ^ 2 - q - 4) * (q ^ 2 + q - 4) < 2 * q ^ 3 * (q - 7) ^ 2 := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, 0 ≤ k ∧ q = 16 + k := ⟨q - 16, by linarith, by ring⟩
  nlinarith [pow_nonneg hk 2, pow_nonneg hk 3, pow_nonneg hk 4, pow_nonneg hk 5]

theorem final_3b_eps1 (q : ℝ) (hq : 16 ≤ q) :
    9 * (q ^ 2 - q - 4) * (q - 2) < 2 * (q - 1) ^ 2 * (q - 6) ^ 2 := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, 0 ≤ k ∧ q = 16 + k := ⟨q - 16, by linarith, by ring⟩
  nlinarith [pow_nonneg hk 2, pow_nonneg hk 3, pow_nonneg hk 4]

theorem final_3a_eps0 (q : ℝ) (hq : 10 ≤ q) :
    2 * (q ^ 2 - q - 4) * (q ^ 2 + q - 4) < q ^ 3 * (q - 5) ^ 2 := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, 0 ≤ k ∧ q = 10 + k := ⟨q - 10, by linarith, by ring⟩
  nlinarith [pow_nonneg hk 2, pow_nonneg hk 3, pow_nonneg hk 4, pow_nonneg hk 5]

theorem final_3a_eps1 (q : ℝ) (hq : 10 ≤ q) :
    2 * (q ^ 2 - q - 4) * (q - 2) < (q - 1) ^ 2 * (q - 4) ^ 2 := by
  obtain ⟨k, hk, rfl⟩ : ∃ k, 0 ≤ k ∧ q = 10 + k := ⟨q - 10, by linarith, by ring⟩
  nlinarith [pow_nonneg hk 2, pow_nonneg hk 3, pow_nonneg hk 4]

end Erdos811R2
