/- Reading edition
Proves that linearly transforming the trailing columns of a matrix multiplies its
determinant by det J, along with a logarithmic power inequality and a denominator
divisibility lemma for rationals.
-/

import Mathlib
set_option autoImplicit false
noncomputable section
namespace PureShimura2.ModelValuationsAndHeights.H.SpanProof
open Matrix

theorem det_cons_linear_map_cast {e e' : ℕ} (h : e' = e) (x : Fin (e + 1) → ℂ) (l : Fin (e + 1) → Fin e → ℂ) (J : Matrix (Fin e') (Fin e') ℂ) :
    (of fun j : Fin (e' + 1) => (Fin.cons (x (j.cast (congrArg (· + 1) h))) fun a => ∑ k, J a k * l (j.cast (congrArg (· + 1) h)) (k.cast h) :
      Fin (e' + 1) → ℂ)).det = J.det * (of fun j => (Fin.cons (x j) (l j) : Fin (e + 1) → ℂ)).det := by
  subst h
  have : J.det = (of (Fin.cons (Fin.cons 1 0) fun i => Fin.cons 0 (J · i)) : Matrix (Fin (e' + 1)) (Fin (e' + 1)) ℂ).det := by
    rw [det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero fun a _ => by simp]
    simp
    exact (det_transpose J).symm
  rw [this, mul_comm, ← det_mul]
  congr 1
  ext j a
  refine Fin.cases ?_ (fun a => ?_) a <;> simp [mul_apply, Fin.sum_univ_succ, mul_comm]

theorem two_mul_add_log_pow_le_pow {Δ N ν L c : ℕ} {B : ℝ} (b : 0 ≤ B) (hPos13 : 0 < N) (hNuPos7 : 0 < ν) (hLPos15 : 0 < L) (h : L ≤ N ^ 4 * Δ ^ 3) :
    2 * (Δ + B + Real.log (L * ν) + 2) ^ c ≤ (Δ + B + Real.log (N * ν) + 2) ^ (3 * c + 1) := by
  have l : ∀ {n : ℕ}, 0 < n → 0 ≤ Real.log n := fun _ => Real.log_natCast_nonneg _
  have hDeltaPos : 0 < Δ := Nat.pos_of_ne_zero fun z => by simp [z] at h; omega
  have a : Real.log L ≤ 4 * Real.log N + 3 * Real.log Δ := by
    have := Real.log_le_log (by positivity) (show (L : ℝ) ≤ N ^ 4 * Δ ^ 3 by exact_mod_cast h)
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at this
  have d := Real.log_le_self (Nat.cast_nonneg Δ)
  have := l hPos13
  have := l hNuPos7
  have := l hLPos15
  have := l hDeltaPos
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity), pow_succ', pow_mul]
  generalize hX : Δ + B + (Real.log N + Real.log ν) + 2 = X
  have hTwoLeX : 2 ≤ X := by linarith
  have : 4 * X ≤ X ^ 3 := by nlinarith [mul_le_mul hTwoLeX hTwoLeX (by norm_num) (by linarith)]
  exact mul_le_mul hTwoLeX (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by linarith)

theorem den_dvd_of_mul_eq_int {x : ℚ} {a q : ℕ} {z : ℤ} (h : (z : ℚ) = a * x) (q0 : 0 < q) (d : a ∣ q) : x.den ∣ q := by
  have a0 : (a : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.pos_of_dvd_of_pos d q0).ne'
  rw [show x = Rat.divInt z a by rw [Rat.divInt_eq_div, h]; simp [a0]]
  exact (Int.natCast_dvd_natCast.1 (Rat.den_dvd z a)).trans d

end PureShimura2.ModelValuationsAndHeights.H.SpanProof
