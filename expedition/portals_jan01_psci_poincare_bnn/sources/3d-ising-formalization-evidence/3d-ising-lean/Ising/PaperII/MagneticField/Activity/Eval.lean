import Ising.PaperII.MagneticField.Activity.RatDefs

/-!
# Stage ExAO, third run: the 2-adic specialisations `B_n(t) mod 2^p` in closed finite form

Paper `manuscript/ising_streamlined_and_supplement_tex/cubic_ising_onsager.tex`, tex 4139-4141
(inventory J134, J135), the case `c = 0` of the two halves of the proof of Theorem
field:affine-dichotomy, written as two explicit finite formulas for `B_n(t) mod 2^p`. They are
the output maps of the explicit residue system of the rational-activity evaluator
(`ExAOMachine.lean`, inventory J129).

* `exAO_spec_odd`: for ODD `t` ("expand in the `(1-y)` basis; only `j < p` survive"),
  `B_n(t) ≡ Σ_{j < p} β_{n,j} (1 - t)^j (mod 2^p)`;
* `exAO_q_eval_even`: for EVEN `t`, `q_m(t) ≡ 0 (mod 2^p)` as soon as `m > p²` ("`[y^r] ρ` is
  a polynomial in `ζ`" and "substitution of the even polynomial kills all `r ≥ p`");
* `exAO_C_eval_even`: for even `t`,
  `C_n(t) ≡ ½ binom(2n, n) + Σ_{m=1}^{p²} binom(2n, n+m) q_m(t) (mod 2^p)`;
* `exAO_spec_even`: for even `t`, `B_n(t) ≡ (1 - t)^{-n} C_n(t) (mod 2^p)` ("division by
  `(1-y)^n`": `1 - t` is a unit modulo `2^p`);
* `exAO_half_residue`, `exAO_pow_mod_two_pow`, `exAO_odd_inv_pow_two_pow`: the halving of a
  residue modulo `2^{p+1}`, and the periodicity of the powers of a unit.

Nothing is evaluated: the formulas hold for all `t, n, p`; the finitely many integers
`q_m(t)` enter as parameters.
-/

set_option autoImplicit false

open Polynomial

namespace Ising3D

/-! ### Odd `t`: the `(1 - y)` basis -/

/-- **`B_n(t) mod 2^p` for odd `t`** (paper tex 4139 with `c = 0`): with
`B_n(y) = Σ_j β_{n,j} (1 - y)^j`, for every odd integer `t`,
`B_n(t) ≡ Σ_{j < p} β_{n,j} (1 - t)^j (mod 2^p)` (the terms with `j ≥ p` vanish since `1 - t`
is even). -/
theorem exAO_spec_odd (t : ℤ) (ht : Odd t) (p n : ℕ) :
    ((aeval t (exAE_B n) : ℤ) : ZMod (2 ^ p)) =
      ∑ j ∈ Finset.range p, ((exAJ_beta n j : ℤ) : ZMod (2 ^ p)) *
        ((1 - t : ℤ) : ZMod (2 ^ p)) ^ j := by
  have h := exAO_affine_beta_expansion t 0 ht Even.zero p n 0
  have hC : (C t + C 0 * X : ℤ[X]) = C t := by
    rw [C_0, zero_mul, add_zero]
  have hC2 : (C (1 - t) + C (-0) * X : ℤ[X]) = C (1 - t) := by
    rw [neg_zero, C_0, zero_mul, add_zero]
  rw [hC, comp_C, coeff_C_zero, hC2] at h
  rw [coe_aeval_eq_eval, h]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← C_pow, coeff_C_zero, Int.cast_pow]

/-! ### Even `t`: the `y` basis -/

/-- **For even `t`, `q_m(t) ≡ 0 (mod 2^p)` when `m > p²`** (paper tex 4141: "`[y^r] ρ(y, ζ)`
is a polynomial in `ζ`, by (field:exposed) with `m = 2r`", and "substitution of the even
polynomial kills all `r ≥ p` modulo `2^p`"): the coefficients `[y^r] q_m` with `r < p` vanish
by the support law (`r³ < 27 m²`), and `t^r ≡ 0` for `r ≥ p`. -/
theorem exAO_q_eval_even (t : ℤ) (ht : Even t) (p m : ℕ) (hm : p ^ 2 < m) :
    ((aeval t (exAE_q m) : ℤ) : ZMod (2 ^ p)) = 0 := by
  have h := exAO_even_comp_coeff (exAE_q m) t 0 ht Even.zero p 0
  have hC : (C t + C 0 * X : ℤ[X]) = C t := by
    rw [C_0, zero_mul, add_zero]
  rw [hC, comp_C, coeff_C_zero] at h
  rw [coe_aeval_eq_eval, h]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hr1 : r < p := Finset.mem_range.1 hr
  have hlt : r ^ 3 < 27 * m ^ 2 := by
    have h1 : r ^ 3 < p ^ 3 := Nat.pow_lt_pow_left hr1 (by norm_num)
    have h2 : p ^ 3 ≤ p ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have h3 : (p ^ 2) ^ 2 < m ^ 2 := Nat.pow_lt_pow_left hm (by norm_num)
    have h4 : (p ^ 2) ^ 2 = p ^ 4 := by ring
    omega
  have h0 : (exAE_q m).coeff r = 0 := by
    have h5 := exAO_coeff_rho_q r m
    rw [exAO_coeff_rho_eq_zero r m (Or.inr (Or.inl hlt))] at h5
    omega
  rw [h0, Int.cast_zero, zero_mul]

/-- The value of `C_n` at an integer: `C_n(t) = ½ binom(2n, n) + Σ_{m=1}^{n} binom(2n, n+m)
q_m(t)` (definition (ons:moment-poly)). -/
theorem exAO_C_eval (t : ℤ) (n : ℕ) :
    aeval t (exAE_C n) = ((n.centralBinom / 2 : ℕ) : ℤ) +
      ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ℤ) * aeval t (exAE_q m) := by
  rw [exAE_C, map_add, map_sum, aeval_C]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_mul, aeval_C]
  rfl

/-- A sum over `1 ≤ m ≤ N` is the sum of the shifted terms over `m < N`. -/
theorem exAO_sum_Icc_one {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, f m = ∑ m ∈ Finset.range N, f (m + 1) := by
  refine Finset.sum_nbij' (fun m ↦ m - 1) (fun m ↦ m + 1) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    have := Finset.mem_Icc.1 hm
    exact Finset.mem_range.2 (by omega)
  · intro m hm
    have := Finset.mem_range.1 hm
    exact Finset.mem_Icc.2 (by omega)
  · intro m hm
    have := Finset.mem_Icc.1 hm
    change m - 1 + 1 = m
    omega
  · intro m _
    rfl
  · intro m hm
    have := Finset.mem_Icc.1 hm
    have e : m - 1 + 1 = m := by omega
    rw [e]

/-- **`C_n(t) mod 2^p` for even `t`** (paper tex 4141): for every even integer `t`,
`C_n(t) ≡ ½ binom(2n, n) + Σ_{m=1}^{p²} binom(2n, n+m) q_m(t) (mod 2^p)`, a fixed finite
combination (the range of `m` depends on `p` only) of the binomial sequences
`n ↦ binom(2n, n+m)`. -/
theorem exAO_C_eval_even (t : ℤ) (ht : Even t) (p n : ℕ) :
    ((aeval t (exAE_C n) : ℤ) : ZMod (2 ^ p)) = ((n.centralBinom / 2 : ℕ) : ZMod (2 ^ p)) +
      ∑ m ∈ Finset.range (p ^ 2), (Nat.choose (2 * n) (n + (m + 1)) : ZMod (2 ^ p)) *
        ((aeval t (exAE_q (m + 1)) : ℤ) : ZMod (2 ^ p)) := by
  have key : ∀ N : ℕ, n ≤ N → p ^ 2 ≤ N →
      ∑ m ∈ Finset.Icc 1 N, (Nat.choose (2 * n) (n + m) : ZMod (2 ^ p)) *
        ((aeval t (exAE_q m) : ℤ) : ZMod (2 ^ p)) =
      ∑ m ∈ Finset.Icc 1 n, (Nat.choose (2 * n) (n + m) : ZMod (2 ^ p)) *
        ((aeval t (exAE_q m) : ℤ) : ZMod (2 ^ p)) ∧
      ∑ m ∈ Finset.Icc 1 N, (Nat.choose (2 * n) (n + m) : ZMod (2 ^ p)) *
        ((aeval t (exAE_q m) : ℤ) : ZMod (2 ^ p)) =
      ∑ m ∈ Finset.Icc 1 (p ^ 2), (Nat.choose (2 * n) (n + m) : ZMod (2 ^ p)) *
        ((aeval t (exAE_q m) : ℤ) : ZMod (2 ^ p)) := by
    intro N hn hp
    constructor
    · symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hn) fun m _ hm ↦ ?_
      have hm2 : n < m := by
        by_contra hle
        have := Finset.mem_Icc.1 ‹m ∈ Finset.Icc 1 N›
        exact hm (Finset.mem_Icc.2 ⟨this.1, by omega⟩)
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    · symm
      refine Finset.sum_subset (Finset.Icc_subset_Icc_right hp) fun m _ hm ↦ ?_
      have hm2 : p ^ 2 < m := by
        by_contra hle
        have := Finset.mem_Icc.1 ‹m ∈ Finset.Icc 1 N›
        exact hm (Finset.mem_Icc.2 ⟨this.1, by omega⟩)
      rw [exAO_q_eval_even t ht p m hm2, mul_zero]
  obtain ⟨k1, k2⟩ := key (max n (p ^ 2)) (le_max_left _ _) (le_max_right _ _)
  rw [exAO_C_eval, Int.cast_add, Int.cast_natCast, Int.cast_sum]
  congr 1
  rw [← exAO_sum_Icc_one (fun m ↦ (Nat.choose (2 * n) (n + m) : ZMod (2 ^ p)) *
    ((aeval t (exAE_q m) : ℤ) : ZMod (2 ^ p))) (p ^ 2), ← k2, k1]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Int.cast_mul, Int.cast_natCast]

/-- If `x^{2^p} = 1`, the powers of `x` depend on the exponent modulo `2^p` only. -/
theorem exAO_pow_mod_two_pow {M : Type*} [Monoid M] (x : M) (p : ℕ) (hx : x ^ 2 ^ p = 1)
    (n : ℕ) : x ^ (n % 2 ^ p) = x ^ n :=
  (pow_eq_pow_mod n hx).symm

/-- For odd `s`, the inverse of `s` modulo `2^p` has `2^p`-th power `1`. -/
theorem exAO_odd_inv_pow_two_pow (s : ℤ) (hs : Odd s) (p : ℕ) :
    (((s : ℤ) : ZMod (2 ^ p))⁻¹) ^ 2 ^ p = 1 := by
  have h1 := exAO_odd_pow_two_pow s hs p
  have h2 : (((s : ℤ) : ZMod (2 ^ p))⁻¹) ^ 2 ^ p * ((s : ℤ) : ZMod (2 ^ p)) ^ 2 ^ p = 1 := by
    rw [← mul_pow, mul_comm, exAO_odd_mul_inv s hs p, one_pow]
  rwa [h1, mul_one] at h2

/-- **`B_n(t) mod 2^p` for even `t`** (paper tex 4141 with `c = 0`: "Division by `(1-y)^n`"):
for every even integer `t`, `1 - t` is a unit modulo `2^p` and
`B_n(t) ≡ (1 - t)^{-n} (½ binom(2n, n) + Σ_{m=1}^{p²} binom(2n, n+m) q_m(t)) (mod 2^p)`.
(For `n = 0` both sides vanish.) -/
theorem exAO_spec_even (t : ℤ) (ht : Even t) (p n : ℕ) :
    ((aeval t (exAE_B n) : ℤ) : ZMod (2 ^ p)) = (((1 - t : ℤ) : ZMod (2 ^ p))⁻¹) ^ n *
      (((n.centralBinom / 2 : ℕ) : ZMod (2 ^ p)) +
        ∑ m ∈ Finset.range (p ^ 2), (Nat.choose (2 * n) (n + (m + 1)) : ZMod (2 ^ p)) *
          ((aeval t (exAE_q (m + 1)) : ℤ) : ZMod (2 ^ p))) := by
  have hs : Odd (1 - t) := Odd.sub_even odd_one ht
  have hCB : exAE_C n = (1 - X) ^ n * exAE_B n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [exAO_C_zero, exAO_B_zero, mul_zero]
    · exact (exAE_height_divisibility n hn).1
  have h1 : aeval t (exAE_C n) = (1 - t) ^ n * aeval t (exAE_B n) := by
    rw [hCB, map_mul, map_pow, map_sub, map_one, aeval_X]
  rw [← exAO_C_eval_even t ht p n, h1, Int.cast_mul, Int.cast_pow, ← mul_assoc, ← mul_pow,
    mul_comm (((1 - t : ℤ) : ZMod (2 ^ p))⁻¹), exAO_odd_mul_inv (1 - t) hs p, one_pow, one_mul]

/-! ### Halving a residue -/

/-- The residue of `⌊N/2⌋` modulo `2^p` is obtained from the residue of `N` modulo `2^{p+1}`
by halving its least nonnegative representative. -/
theorem exAO_half_residue (p N : ℕ) :
    ((((N : ZMod (2 ^ (p + 1))).val / 2 : ℕ)) : ZMod (2 ^ p)) = ((N / 2 : ℕ) : ZMod (2 ^ p)) := by
  rw [ZMod.val_natCast, pow_succ', Nat.mod_mul_right_div_self, ZMod.natCast_mod]

end Ising3D
