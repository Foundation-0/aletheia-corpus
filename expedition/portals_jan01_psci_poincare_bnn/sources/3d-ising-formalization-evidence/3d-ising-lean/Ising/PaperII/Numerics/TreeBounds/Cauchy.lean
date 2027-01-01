import Ising.PaperII.Numerics.TreeBounds.Sys

/-!
# Order-34 speed-up S4: the discrete Cauchy estimate and the moments of `|w - 1|` (II.1, II.2)

The moments are taken over the roots of unity.

Statements from the design of 17 December 2026
(`IsingNonDFinite_data/evidence/paper2_2026_12_17/design_bounds/`, `PLAN.md` section 3): a
sharper tree-graph bound on the moment polynomials whose coefficient bound shows that five CRT
primes suffice for the order-34 computation of the hand-off repository.
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

noncomputable section

/-- Orthogonality of the `M`-th roots of unity: `Σ_{j<M} ζ^{jn} = M·[M ∣ n]`. -/
theorem bnd_aux_cau_geom_sum {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M) (n : ℕ) :
    ∑ j ∈ Finset.range M, ζ ^ (j * n) = if M ∣ n then (M : ℂ) else 0 := by
  have hpow : ∀ j : ℕ, ζ ^ (j * n) = (ζ ^ n) ^ j := fun j ↦ by rw [← pow_mul, mul_comm]
  simp only [hpow]
  split_ifs with h
  · rw [(hζ.pow_eq_one_iff_dvd n).2 h]
    simp
  · have hne : ζ ^ n - 1 ≠ 0 := sub_ne_zero.2 fun h1 ↦ h ((hζ.pow_eq_one_iff_dvd n).1 h1)
    have hg := geom_sum_mul (ζ ^ n) M
    have h1 : (ζ ^ n) ^ M = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [h1, sub_self] at hg
    exact (mul_eq_zero.1 hg).resolve_right hne

/-- For `i, k < M`, `M ∣ i + (M - k)` exactly when `i = k`. -/
theorem bnd_aux_cau_dvd_iff {M i k : ℕ} (hi : i < M) (hk : k < M) :
    M ∣ i + (M - k) ↔ i = k := by
  constructor
  · rintro ⟨c, hc⟩
    rcases c with _ | _ | c
    · omega
    · omega
    · have : 2 * M ≤ M * (c + 1 + 1) := by nlinarith
      omega
  · rintro rfl
    exact ⟨1, by omega⟩

/-- **Discrete Fourier inversion.** For `natDegree P < M`, `k < M` and a primitive `M`-th root of
unity `ζ`: `Σ_{j<M} P(ζ^j) ζ^{j(M-k)} = M · [X^k] P`. -/
theorem bnd_aux_cau_fourier (P : ℂ[X]) {M : ℕ} (hM : P.natDegree < M) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ M) {k : ℕ} (hk : k < M) :
    ∑ j ∈ Finset.range M, P.eval (ζ ^ j) * ζ ^ (j * (M - k)) = (M : ℂ) * P.coeff k := by
  simp only [eval_eq_sum_range' hM, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ i ∈ Finset.range M, ∑ j ∈ Finset.range M,
      P.coeff i * (ζ ^ j) ^ i * ζ ^ (j * (M - k)) =
        P.coeff i * (if M ∣ i + (M - k) then (M : ℂ) else 0) := by
    intro i _
    rw [← bnd_aux_cau_geom_sum hζ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, ← pow_mul, ← pow_add, mul_add]
  rw [Finset.sum_congr rfl hterm]
  rw [Finset.sum_eq_single k]
  · simp only [(bnd_aux_cau_dvd_iff hk hk).2 rfl, ↓reduceIte, mul_comm]
  · intro b hb hbk
    simp only [(bnd_aux_cau_dvd_iff (Finset.mem_range.1 hb) hk), hbk, ↓reduceIte, mul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 hk) h

/-- **Discrete Cauchy estimate.** For a complex polynomial of degree `< M` and a primitive `M`-th
root of unity `ζ`, every coefficient is at most the mean of `|P|` over the `M`-th roots of unity. -/
theorem bnd_coeff_le_mean_roots (P : ℂ[X]) (M : ℕ) (hM : P.natDegree < M) (ζ : ℂ)
    (hζ : IsPrimitiveRoot ζ M) (k : ℕ) :
    ‖P.coeff k‖ ≤ (M : ℝ)⁻¹ * ∑ j ∈ Finset.range M, ‖P.eval (ζ ^ j)‖ := by
  have hM0 : M ≠ 0 := by omega
  have hnorm : ∀ j : ℕ, ‖ζ ^ j‖ = 1 := fun j ↦ by rw [norm_pow, hζ.norm'_eq_one hM0, one_pow]
  rcases lt_or_ge k M with hk | hk
  · have hMpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero hM0
    have h2 : (M : ℝ) * ‖P.coeff k‖ ≤ ∑ j ∈ Finset.range M, ‖P.eval (ζ ^ j)‖ := by
      calc (M : ℝ) * ‖P.coeff k‖ = ‖(M : ℂ) * P.coeff k‖ := by
            rw [norm_mul, Complex.norm_natCast]
        _ = ‖∑ j ∈ Finset.range M, P.eval (ζ ^ j) * ζ ^ (j * (M - k))‖ := by
            rw [bnd_aux_cau_fourier P hM hζ hk]
        _ ≤ ∑ j ∈ Finset.range M, ‖P.eval (ζ ^ j) * ζ ^ (j * (M - k))‖ := norm_sum_le _ _
        _ = ∑ j ∈ Finset.range M, ‖P.eval (ζ ^ j)‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_mul, pow_mul, norm_pow, hnorm, one_pow, mul_one]
    rw [inv_mul_eq_div, le_div_iff₀ hMpos, mul_comm]
    exact h2
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), norm_zero]
    positivity

/-- On the unit circle, `|w - 1|^{2r} = (-1)^r (w - 1)^{2r} w^{M-r}` whenever `w^M = 1`, `r ≤ M`. -/
theorem bnd_aux_cau_norm_sub_one_pow {w : ℂ} {M r : ℕ} (hw : ‖w‖ = 1) (hwM : w ^ M = 1)
    (hr : r ≤ M) :
    ((‖w - 1‖ ^ (2 * r) : ℝ) : ℂ) = (-1) ^ r * (w - 1) ^ (2 * r) * w ^ (M - r) := by
  have hw0 : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw
    exact zero_ne_one hw
  have hconj : (starRingEnd ℂ) w = w⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [mul_comm, Complex.mul_conj', hw]
    simp
  have hinv : w ^ (M - r) = (w ^ r)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [← pow_add, Nat.sub_add_cancel hr, hwM]
  have hsq : ((‖w - 1‖ ^ 2 : ℝ) : ℂ) = (-1) * (w - 1) ^ 2 * w⁻¹ := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sub, hconj, map_one]
    field_simp
    ring
  rw [pow_mul, Complex.ofReal_pow, hsq, hinv, mul_pow, mul_pow, ← pow_mul, inv_pow]

/-- **Exact even moments.** For `2r < M`, `Σ_{j<M} |ζ^j - 1|^{2r} = M · binom(2r, r)`. -/
theorem bnd_aux_cau_even_moment {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ M) (r : ℕ)
    (hr : 2 * r < M) :
    ∑ j ∈ Finset.range M, ‖ζ ^ j - 1‖ ^ (2 * r) = (M : ℝ) * ((2 * r).choose r : ℝ) := by
  have hM0 : M ≠ 0 := by omega
  set Q : ℂ[X] := C ((-1) ^ r) * (X + C (-1)) ^ (2 * r) with hQ
  have hQdeg : Q.natDegree < M := by
    refine lt_of_le_of_lt ?_ hr
    rw [hQ]
    compute_degree!
  have hQcoeff : Q.coeff r = ((2 * r).choose r : ℂ) := by
    rw [hQ, coeff_C_mul, coeff_X_add_C_pow, show 2 * r - r = r by omega, ← mul_assoc,
      ← mul_pow]
    simp
  have hpt : ∀ j : ℕ, ((‖ζ ^ j - 1‖ ^ (2 * r) : ℝ) : ℂ) = Q.eval (ζ ^ j) * ζ ^ (j * (M - r)) := by
    intro j
    have hw : ‖ζ ^ j‖ = 1 := by rw [norm_pow, hζ.norm'_eq_one hM0, one_pow]
    have hwM : (ζ ^ j) ^ M = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [bnd_aux_cau_norm_sub_one_pow hw hwM (by omega), hQ, pow_mul ζ j]
    simp [sub_eq_add_neg]
  have hsum := bnd_aux_cau_fourier Q hQdeg hζ (show r < M by omega)
  rw [hQcoeff] at hsum
  simp only [← hpt] at hsum
  exact_mod_cast hsum

/-- `z ≤ 1 + z²/4` multiplied by `z^{2r}`: `z^{2r+1} ≤ z^{2r} + z^{2r+2}/4` for real `z`. -/
theorem bnd_aux_cau_odd_pow_le (z : ℝ) (r : ℕ) :
    z ^ (2 * r + 1) ≤ z ^ (2 * r) + z ^ (2 * (r + 1)) / 4 := by
  have h0 : 0 ≤ z ^ (2 * r) * (z / 2 - 1) ^ 2 := by
    rw [pow_mul]
    positivity
  have e : z ^ (2 * r) + z ^ (2 * (r + 1)) / 4 - z ^ (2 * r + 1) =
      z ^ (2 * r) * (z / 2 - 1) ^ 2 := by ring
  linarith

/-- **Exact even moments on the roots of unity** (`|w - 1|^{2r} = (2 - w - w⁻¹)^r`), and the odd
ones bounded: for `2r + 2 < M`, `(1/M) Σ_j |ζ^j - 1|^m ≤ μ_m`, with equality for even `m`. -/
theorem bnd_moment_roots (M : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ M) (m : ℕ) (hm : m + 2 < M) :
    (M : ℝ)⁻¹ * ∑ j ∈ Finset.range M, ‖ζ ^ j - 1‖ ^ m ≤ (bnd_moment m : ℝ) := by
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  rcases Nat.even_or_odd' m with ⟨r, rfl | rfl⟩
  · have hb : bnd_moment (2 * r) = ((2 * r).choose r : ℚ) := by
      simp [bnd_moment]
    rw [bnd_aux_cau_even_moment hζ r (by omega), hb, ← mul_assoc, inv_mul_cancel₀ hMpos.ne',
      one_mul]
    push_cast
    exact le_rfl
  · have hb : bnd_moment (2 * r + 1) =
        ((2 * r).choose r : ℚ) + ((2 * (r + 1)).choose (r + 1) : ℚ) / 4 := by
      simp only [bnd_moment, show (2 * r + 1) % 2 = 1 by omega, show 2 * r + 1 - 1 = 2 * r by omega,
        show 2 * r + 1 + 1 = 2 * (r + 1) by omega]
      simp
    have hle : ∑ j ∈ Finset.range M, ‖ζ ^ j - 1‖ ^ (2 * r + 1) ≤
        ∑ j ∈ Finset.range M, ‖ζ ^ j - 1‖ ^ (2 * r) +
          (∑ j ∈ Finset.range M, ‖ζ ^ j - 1‖ ^ (2 * (r + 1))) / 4 := by
      rw [Finset.sum_div, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ ↦ bnd_aux_cau_odd_pow_le _ r
    rw [bnd_aux_cau_even_moment hζ r (by omega), bnd_aux_cau_even_moment hζ (r + 1) (by omega)]
      at hle
    rw [hb, inv_mul_le_iff₀ hMpos]
    push_cast
    linarith

end

end Ising3D
