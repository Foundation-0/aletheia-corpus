import Ising.PaperII.MagneticField.Activity.RatDefs
import Ising.PaperII.Moments.Thermodynamics.Main

/-!
# Stage ExAO, third run: the size of the integers `I_n = b^{2n} B_n(a/b)`

Paper `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, tex 4106-4111
(inventory J129): "For a rational physical activity `y = a/b ∈ (0,1)` with `b > 0` odd, this
gives a direct one-input residue machine for the integer `I_n = b^{2n} B_n(a/b)`. Since
`0 ≤ M_n ≤ 1`, `0 ≤ I_n ≤ ½ (4b³/(b-a))^n`, `M_n = 2 (b-a)^n I_n/(4^n b^{3n})`. Exact
reconstruction therefore requires precision linear in `n` for fixed `a, b`."

Here `y = e^{-4K}` (`exAE_y K`), `M_n(K) = 2 d^n B_n(y)` with `d = (1 - y)/4` (`exAE_M n K`),
and `I_n = exAO_I a b n`. Oddness of `b` is not needed in this file.

* `exAO_activity_coupling`: an activity `a/b ∈ (0,1)` is `e^{-4K}` for a coupling `K > 0`;
* `exAO_I_moment`: `M_n(K) = 2 (b-a)^n I_n/(4^n b^{3n})` when `e^{-4K} = a/b`;
* `exAO_I_bounds`: `0 ≤ I_n ≤ ½ (4b³/(b-a))^n`, and the same bound without division,
  `2 (b-a)^n I_n ≤ 4^n b^{3n}`;
* `exAO_I_precision`: precision linear in `n` suffices: if `4b³ ≤ 2^c (b-a)`, then `I_n` is
  the least nonnegative representative of its residue modulo `2^{cn}`.
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

/-- A rational activity `y = a/b ∈ (0,1)` (`0 < a < b`) is the activity `e^{-4K}` of a
coupling `K > 0` (namely `K = -¼ log(a/b)`). -/
theorem exAO_activity_coupling (a b : ℤ) (ha : 0 < a) (hab : a < b) :
    ∃ K : ℝ, 0 < K ∧ Real.exp (-4 * K) = (a : ℝ) / (b : ℝ) := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hbR : (0 : ℝ) < (b : ℝ) := haR.trans habR
  have hpos : (0 : ℝ) < (a : ℝ) / (b : ℝ) := div_pos haR hbR
  have hlt : (a : ℝ) / (b : ℝ) < 1 := (div_lt_one hbR).2 habR
  have hlog : Real.log ((a : ℝ) / (b : ℝ)) < 0 := Real.log_neg hpos hlt
  refine ⟨-(Real.log ((a : ℝ) / (b : ℝ))) / 4, by linarith, ?_⟩
  have e : -4 * (-(Real.log ((a : ℝ) / (b : ℝ))) / 4) = Real.log ((a : ℝ) / (b : ℝ)) := by
    ring
  rw [e, Real.exp_log hpos]

/-- **`M_n = 2 (b-a)^n I_n/(4^n b^{3n})`** (paper tex 4108): if `e^{-4K} = a/b` with `b ≠ 0`,
then for every `n ≥ 1` the moment `M_n(K) = 2 d^n B_n(y)` of the thermodynamic measure is
`2 (b-a)^n I_n/(4^n b^{3n})`, where `I_n = b^{2n} B_n(a/b)`. -/
theorem exAO_I_moment (a b : ℤ) (hb : b ≠ 0) (K : ℝ)
    (hK : Real.exp (-4 * K) = (a : ℝ) / (b : ℝ)) (n : ℕ) (hn : 1 ≤ n) :
    exAE_M n K =
      2 * ((b : ℝ) - (a : ℝ)) ^ n * (exAO_I a b n : ℝ) / (4 ^ n * (b : ℝ) ^ (3 * n)) := by
  have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.2 hb
  have hy : exAE_y K = (a : ℝ) / (b : ℝ) := hK
  have hd : exAE_d K = ((b : ℝ) - (a : ℝ)) / (4 * (b : ℝ)) := by
    rw [exAE_d, hy]
    field_simp
  have h3 : (b : ℝ) ^ (3 * n) = (b : ℝ) ^ n * (b : ℝ) ^ (2 * n) := by
    rw [← pow_add]
    congr 1
    ring
  rw [exAG_M_eq K n hn, exAO_I_real a b hb n, hy, hd, div_pow, mul_pow, h3]
  field_simp

/-- **`0 ≤ I_n ≤ ½ (4b³/(b-a))^n`** (paper tex 4107-4108: "Since `0 ≤ M_n ≤ 1`, ..."): for a
rational activity `a/b ∈ (0,1)` (`0 < a < b`) and every `n ≥ 1`, the integer
`I_n = b^{2n} B_n(a/b)` is nonnegative and at most `½ (4b³/(b-a))^n`; equivalently, without
division, `2 (b-a)^n I_n ≤ 4^n b^{3n}`. -/
theorem exAO_I_bounds (a b : ℤ) (ha : 0 < a) (hab : a < b) (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ exAO_I a b n ∧
      (exAO_I a b n : ℝ) ≤ 1 / 2 * (4 * (b : ℝ) ^ 3 / ((b : ℝ) - (a : ℝ))) ^ n ∧
      2 * (b - a) ^ n * exAO_I a b n ≤ 4 ^ n * b ^ (3 * n) := by
  obtain ⟨K, hK0, hK⟩ := exAO_activity_coupling a b ha hab
  have hb0 : b ≠ 0 := by omega
  have hM := exAO_I_moment a b hb0 K hK n hn
  obtain ⟨hM0, hM1⟩ := exAG_moment_bound K hK0.le n hn
  have hM2 : exAE_M n K ≤ 1 := hM1.trans (min_le_left _ _)
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have habR : (a : ℝ) < (b : ℝ) := by exact_mod_cast hab
  have hbR : (0 : ℝ) < (b : ℝ) := haR.trans habR
  have hbaR : (0 : ℝ) < (b : ℝ) - (a : ℝ) := sub_pos.2 habR
  have hD : (0 : ℝ) < 4 ^ n * (b : ℝ) ^ (3 * n) := by positivity
  have hP : (0 : ℝ) < ((b : ℝ) - (a : ℝ)) ^ n := pow_pos hbaR n
  rw [hM] at hM0 hM2
  have h1 : 0 ≤ 2 * ((b : ℝ) - (a : ℝ)) ^ n * (exAO_I a b n : ℝ) := by
    have h := mul_nonneg hM0 hD.le
    rwa [div_mul_cancel₀ _ hD.ne'] at h
  have hI0 : (0 : ℝ) ≤ (exAO_I a b n : ℝ) :=
    nonneg_of_mul_nonneg_right h1 (by positivity)
  have h2 : 2 * ((b : ℝ) - (a : ℝ)) ^ n * (exAO_I a b n : ℝ) ≤ 4 ^ n * (b : ℝ) ^ (3 * n) := by
    rwa [div_le_one hD] at hM2
  refine ⟨by exact_mod_cast hI0, ?_, by exact_mod_cast h2⟩
  rw [div_pow, mul_pow, ← pow_mul, ← mul_div_assoc, le_div_iff₀ hP]
  linarith

/-- **Precision linear in `n` suffices** (paper tex 4110: "Exact reconstruction therefore
requires precision linear in `n` for fixed `a, b`"): let `0 < a < b` and let `c` be such that
`4b³ ≤ 2^c (b-a)`. Then for every `n ≥ 1` the integer `I_n` is the least nonnegative
representative of its residue modulo `2^{cn}`. -/
theorem exAO_I_precision (a b : ℤ) (ha : 0 < a) (hab : a < b) (c : ℕ)
    (hc : 4 * b ^ 3 ≤ 2 ^ c * (b - a)) (n : ℕ) (hn : 1 ≤ n) :
    exAO_I a b n = ((((exAO_I a b n : ℤ) : ZMod (2 ^ (c * n))).val : ℕ) : ℤ) := by
  obtain ⟨h0, -, h2⟩ := exAO_I_bounds a b ha hab n hn
  have hba : 0 < b - a := by omega
  have hP : 0 < (b - a) ^ n := pow_pos hba n
  have h3 : 4 ^ n * b ^ (3 * n) ≤ 2 ^ (c * n) * (b - a) ^ n := by
    have hb : 0 ≤ b := by omega
    have h : (4 * b ^ 3) ^ n ≤ (2 ^ c * (b - a)) ^ n :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num) (pow_nonneg hb 3)) hc n
    rwa [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at h
  have h4 : 2 * exAO_I a b n ≤ 2 ^ (c * n) := by
    have h : (2 * exAO_I a b n) * (b - a) ^ n ≤ 2 ^ (c * n) * (b - a) ^ n := by linarith
    exact le_of_mul_le_mul_right h hP
  have h5 : exAO_I a b n < 2 ^ (c * n) := by
    have h : (0 : ℤ) < 2 ^ (c * n) := by positivity
    linarith
  rw [ZMod.val_intCast]
  push_cast
  exact (Int.emod_eq_of_lt h0 h5).symm

end Ising3D
