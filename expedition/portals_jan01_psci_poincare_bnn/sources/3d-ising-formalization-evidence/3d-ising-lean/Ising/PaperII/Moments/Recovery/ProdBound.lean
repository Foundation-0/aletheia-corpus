import Ising.Shared.Foundations.Prelude

/-!
# Stage ExAF: the induction along the divisor recursion (generic part of J109)

Appendix "Integer product factors and convergence" of
`manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, tex 3955 (inventory
entry J109): on the circle `|y| = 2/3` one has `|B_n(y)| ≤ (2/11) 111^n`, and the claim is
`|A_n(y)| ≤ 111^n/(3n)`. "The case `n = 1` is immediate. In the induction in
(field:product-recursion), after division by `111^n`, the proper-divisor contribution for `m = 1`
is at most `3^{-n}`. For `m ≥ 2` write `r = n/m ≥ 2`; each normalized contribution is at most
`m (3m)^{-r} ≤ 3^{-r} 2^{1-r}`. Thus for `n ≥ 3` the sum including `B_n` is at most
`2/11 + 1/27 + Σ_{r ≥ 2} 3^{-r} 2^{1-r} = 2/11 + 1/27 + 1/15 < 1/3`. For `n = 2` use
`2/11 + 1/9 < 1/3`."

This file contains the argument for arbitrary complex sequences `A`, `B` related by the triangular
relation `n A_n = B_n - Σ_{m ∣ n, m < n} m A_m^{n/m}` and an arbitrary constant `c > 0` in place
of `111`:

* `exAF_pb_term_le`: `m (3m)^{-r} ≤ 3^{-r} 2^{1-r}` for `m, r ≥ 2`;
* `exAF_pb_divisor_sum`: `2/11 + Σ_{m ∣ n, m < n} m (3m)^{-n/m} ≤ 1/3` for every `n ≥ 1`;
* `exAF_pb_bound`: if `|B_n| ≤ (2/11) c^n` for all `n ≥ 1`, then `|A_n| ≤ c^n/(3n)` for all
  `n ≥ 1`.

Everything here is generic: no moment polynomial occurs.
-/

set_option autoImplicit false

namespace Ising3D

/-- "Each normalized contribution is at most `m (3m)^{-r} ≤ 3^{-r} 2^{1-r}`" (tex 3955), for
`m ≥ 2` and `r ≥ 2`. -/
theorem exAF_pb_term_le (m r : ℕ) (hm : 2 ≤ m) (hr : 2 ≤ r) :
    (m : ℝ) * (1 / (3 * (m : ℝ))) ^ r ≤ (1 / 3) ^ r * (1 / 2) ^ (r - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hsplit : (1 / (3 * (m : ℝ))) = 1 / 3 * (1 / (m : ℝ)) := by
    field_simp
  have heq : (m : ℝ) * (1 / (3 * (m : ℝ))) ^ (k + 1) = (1 / 3) ^ (k + 1) * (1 / (m : ℝ)) ^ k := by
    rw [hsplit, mul_pow, pow_succ (1 / (m : ℝ)) k]
    field_simp
  have hle : (1 / (m : ℝ)) ^ k ≤ (1 / 2) ^ k :=
    pow_le_pow_left₀ (by positivity) (one_div_le_one_div_of_le two_pos hm2) k
  rw [heq, Nat.add_sub_cancel]
  exact mul_le_mul_of_nonneg_left hle (by positivity)

/-- A proper divisor `m ≠ 1` of `n ≥ 1` satisfies `m ≥ 2` and `n / m ≥ 2`. -/
theorem exAF_pb_quot_ge (n m : ℕ) (hn : 1 ≤ n) (hm : m ∈ n.properDivisors) (hm1 : m ≠ 1) :
    2 ≤ m ∧ 2 ≤ n / m := by
  rw [Nat.mem_properDivisors] at hm
  have hpos : 0 < m := Nat.pos_of_dvd_of_pos hm.1 hn
  have hle : m ≤ n - m := Nat.le_of_dvd (by omega) (Nat.dvd_sub hm.1 (dvd_refl m))
  refine ⟨by omega, ?_⟩
  rw [Nat.le_div_iff_mul_le hpos]
  omega

/-- The finite geometric sum of the induction of tex 3955 in closed form: for `N ≥ 1`,
`Σ_{r = 2}^{N} 3^{-r} 2^{1-r} ≤ 1/15 - (2/5) 6^{-N}` (in fact with equality). -/
theorem exAF_pb_geom_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ r ∈ Finset.Icc 2 N, (1 / 3 : ℝ) ^ r * (1 / 2) ^ (r - 1) ≤
      1 / 15 - 2 / 5 * (1 / 6) ^ N := by
  induction N, hN using Nat.le_induction with
  | base => norm_num
  | succ N hN ih =>
    have hterm : (1 / 3 : ℝ) ^ (N + 1) * (1 / 2) ^ (N + 1 - 1) = 1 / 3 * (1 / 6) ^ N := by
      rw [Nat.add_sub_cancel, pow_succ, show (1 / 6 : ℝ) = 1 / 3 * (1 / 2) by norm_num, mul_pow]
      ring
    rw [Finset.sum_Icc_succ_top (by omega), hterm, pow_succ]
    linarith

/-- The normalised sum of the induction of tex 3955: for every `n ≥ 1`,
`2/11 + Σ_{m ∣ n, m < n} m (3m)^{-n/m} ≤ 1/3` (the paper's cases `n = 1`, `n = 2` with
`2/11 + 1/9 < 1/3`, and `n ≥ 3` with `2/11 + 1/27 + 1/15 < 1/3`). -/
theorem exAF_pb_divisor_sum (n : ℕ) (hn : 1 ≤ n) :
    2 / 11 + ∑ m ∈ n.properDivisors, (m : ℝ) * (1 / (3 * (m : ℝ))) ^ (n / m) ≤ 1 / 3 := by
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · interval_cases n
    · rw [Nat.properDivisors_one, Finset.sum_empty]
      norm_num
    · rw [Nat.prime_two.properDivisors, Finset.sum_singleton]
      norm_num
  · have hn0 : n ≠ 0 := by omega
    have h1 : 1 ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr (by omega)
    have hone : ((1 : ℕ) : ℝ) * (1 / (3 * ((1 : ℕ) : ℝ))) ^ (n / 1) ≤ 1 / 27 := by
      rw [Nat.div_one, Nat.cast_one, mul_one, one_mul]
      calc (1 / 3 : ℝ) ^ n ≤ (1 / 3) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h3
        _ = 1 / 27 := by norm_num
    have hinj : Set.InjOn (fun m : ℕ => n / m) ↑(n.properDivisors.erase 1) := by
      intro a ha b hb hab
      have ha2 := Finset.mem_coe.mp ha
      have hb2 := Finset.mem_coe.mp hb
      rw [Finset.mem_erase, Nat.mem_properDivisors] at ha2 hb2
      calc a = n / (n / a) := (Nat.div_div_self ha2.2.1 hn0).symm
        _ = n / (n / b) := by rw [show n / a = n / b from hab]
        _ = b := Nat.div_div_self hb2.2.1 hn0
    have hsub : (n.properDivisors.erase 1).image (fun m : ℕ => n / m) ⊆ Finset.Icc 2 n := by
      intro r hr
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
      rw [Finset.mem_erase] at hm
      exact Finset.mem_Icc.mpr ⟨(exAF_pb_quot_ge n m hn hm.2 hm.1).2, Nat.div_le_self n m⟩
    have hrest : ∑ m ∈ n.properDivisors.erase 1, (m : ℝ) * (1 / (3 * (m : ℝ))) ^ (n / m) ≤
        1 / 15 := by
      calc ∑ m ∈ n.properDivisors.erase 1, (m : ℝ) * (1 / (3 * (m : ℝ))) ^ (n / m)
          ≤ ∑ m ∈ n.properDivisors.erase 1, (1 / 3 : ℝ) ^ (n / m) * (1 / 2) ^ (n / m - 1) := by
            refine Finset.sum_le_sum fun m hm => ?_
            rw [Finset.mem_erase] at hm
            have h2 := exAF_pb_quot_ge n m hn hm.2 hm.1
            exact exAF_pb_term_le m (n / m) h2.1 h2.2
        _ = ∑ r ∈ (n.properDivisors.erase 1).image (fun m : ℕ => n / m),
              (1 / 3 : ℝ) ^ r * (1 / 2) ^ (r - 1) :=
            (Finset.sum_image (f := fun r : ℕ => (1 / 3 : ℝ) ^ r * (1 / 2) ^ (r - 1)) hinj).symm
        _ ≤ ∑ r ∈ Finset.Icc 2 n, (1 / 3 : ℝ) ^ r * (1 / 2) ^ (r - 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
        _ ≤ 1 / 15 - 2 / 5 * (1 / 6) ^ n := exAF_pb_geom_le n hn
        _ ≤ 1 / 15 := by
            have hpos : (0 : ℝ) ≤ 2 / 5 * (1 / 6) ^ n := by positivity
            linarith
    rw [← Finset.add_sum_erase _ _ h1]
    linarith

/-- **Induction along the divisor recursion** (tex 3955). Let `A, B : ℕ → ℂ` satisfy the
triangular relation `n A_n = B_n - Σ_{m ∣ n, m < n} m A_m^{n/m}` for `n ≥ 1`, and let
`|B_n| ≤ (2/11) c^n` for all `n ≥ 1`, with `c > 0`. Then `|A_n| ≤ c^n/(3n)` for all `n ≥ 1`. -/
theorem exAF_pb_bound (c : ℝ) (hc : 0 < c) (A B : ℕ → ℂ)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      (n : ℂ) * A n = B n - ∑ m ∈ n.properDivisors, (m : ℂ) * A m ^ (n / m))
    (hB : ∀ n : ℕ, 1 ≤ n → ‖B n‖ ≤ 2 / 11 * c ^ n) (n : ℕ) (hn : 1 ≤ n) :
    ‖A n‖ ≤ c ^ n / (3 * n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    have hcn : 0 < c ^ n := pow_pos hc n
    have hterm : ∀ m ∈ n.properDivisors, ‖(m : ℂ) * A m ^ (n / m)‖ ≤
        c ^ n * ((m : ℝ) * (1 / (3 * (m : ℝ))) ^ (n / m)) := by
      intro m hm
      rw [Nat.mem_properDivisors] at hm
      have hm1 : 1 ≤ m := Nat.pos_of_dvd_of_pos hm.1 hn
      have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
      have hpow : ‖A m‖ ^ (n / m) ≤ (c ^ m / (3 * (m : ℝ))) ^ (n / m) :=
        pow_le_pow_left₀ (norm_nonneg _) (ih m hm.2 hm1) _
      have heq : (c ^ m / (3 * (m : ℝ))) ^ (n / m) = c ^ n * (1 / (3 * (m : ℝ))) ^ (n / m) := by
        rw [div_eq_mul_one_div, mul_pow, ← pow_mul, Nat.mul_div_cancel' hm.1]
      rw [norm_mul, norm_pow, Complex.norm_natCast]
      calc (m : ℝ) * ‖A m‖ ^ (n / m) ≤ (m : ℝ) * (c ^ m / (3 * (m : ℝ))) ^ (n / m) :=
            mul_le_mul_of_nonneg_left hpow hm0.le
        _ = c ^ n * ((m : ℝ) * (1 / (3 * (m : ℝ))) ^ (n / m)) := by
            rw [heq]
            ring
    have hsum : ‖∑ m ∈ n.properDivisors, (m : ℂ) * A m ^ (n / m)‖ ≤
        c ^ n * ∑ m ∈ n.properDivisors, (m : ℝ) * (1 / (3 * (m : ℝ))) ^ (n / m) := by
      rw [Finset.mul_sum]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    have hmain : (n : ℝ) * ‖A n‖ ≤ c ^ n * (1 / 3) := by
      calc (n : ℝ) * ‖A n‖ = ‖(n : ℂ) * A n‖ := by rw [norm_mul, Complex.norm_natCast]
        _ = ‖B n - ∑ m ∈ n.properDivisors, (m : ℂ) * A m ^ (n / m)‖ := by rw [hrec n hn]
        _ ≤ ‖B n‖ + ‖∑ m ∈ n.properDivisors, (m : ℂ) * A m ^ (n / m)‖ := norm_sub_le _ _
        _ ≤ 2 / 11 * c ^ n +
              c ^ n * ∑ m ∈ n.properDivisors, (m : ℝ) * (1 / (3 * (m : ℝ))) ^ (n / m) :=
            add_le_add (hB n hn) hsum
        _ = c ^ n *
              (2 / 11 + ∑ m ∈ n.properDivisors, (m : ℝ) * (1 / (3 * (m : ℝ))) ^ (n / m)) := by
            ring
        _ ≤ c ^ n * (1 / 3) := mul_le_mul_of_nonneg_left (exAF_pb_divisor_sum n hn) hcn.le
    rw [le_div_iff₀ (by positivity)]
    linarith

end Ising3D
