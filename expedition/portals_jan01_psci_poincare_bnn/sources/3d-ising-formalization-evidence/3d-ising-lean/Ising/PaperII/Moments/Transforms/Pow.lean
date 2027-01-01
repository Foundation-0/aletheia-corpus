import Ising.Shared.Foundations.Prelude

/-!
# Stage ExAA: powers of 2-adically close elements

The precision lemma of `cubic_ising_onsager.tex`, tex 3957 (inventory entry J110, generic part):
"In an integer polynomial ring, `X ≡ Y (mod 2^p)`, `p ≥ 1`, implies
`X^r ≡ Y^r (mod 2^{p + v₂(r)})` by odd-power factorization and repeated squaring." It shows that
there is no cumulative loss of binary precision along the divisor recursion
(field:product-recursion).

* `exAA_two_pow_dvd_sq_sub_sq`: one squaring step gains one power of `2`;
* `exAA_two_pow_dvd_pow_sub_pow`: the statement for `r = 2^v · s`;
* `exAA_two_adic_pow`, `exAA_two_adic_pow_multiplicity`: the statement with
  `v₂(r) = padicValNat 2 r = multiplicity 2 r`, in any commutative ring (`r = 0` is trivial:
  `X^0 - Y^0 = 0`).

The hypothesis `p ≥ 1` cannot be dropped (`x = 1`, `y = 0`, `r = 2`).
-/

set_option autoImplicit false

namespace Ising3D

/-- Repeated squaring: if `2^q ∣ a - b` with `q ≥ 1`, then `2^{q+1} ∣ a² - b²`. -/
theorem exAA_two_pow_dvd_sq_sub_sq {R : Type*} [CommRing R] (a b : R) (q : ℕ) (hq : 1 ≤ q)
    (h : (2 : R) ^ q ∣ a - b) : (2 : R) ^ (q + 1) ∣ a ^ 2 - b ^ 2 := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨q', rfl⟩ : ∃ q', q = q' + 1 := ⟨q - 1, by omega⟩
  refine ⟨c * (2 ^ q' * c + b), ?_⟩
  have ha : a = b + 2 ^ (q' + 1) * c := by linear_combination hc
  rw [ha]
  ring

/-- If `2^p ∣ x - y` with `p ≥ 1`, then `2^{p+v} ∣ x^{2^v s} - y^{2^v s}` (odd-power factorisation
for the factor `s`, then `v` squarings). -/
theorem exAA_two_pow_dvd_pow_sub_pow {R : Type*} [CommRing R] (x y : R) (p v s : ℕ) (hp : 1 ≤ p)
    (h : (2 : R) ^ p ∣ x - y) :
    (2 : R) ^ (p + v) ∣ x ^ (2 ^ v * s) - y ^ (2 ^ v * s) := by
  induction v with
  | zero => simpa using h.trans (sub_dvd_pow_sub_pow x y s)
  | succ v ih =>
    have h2 := exAA_two_pow_dvd_sq_sub_sq _ _ (p + v) (by omega) ih
    rw [← pow_mul, ← pow_mul] at h2
    have e : 2 ^ (v + 1) * s = 2 ^ v * s * 2 := by ring
    rw [e]
    exact h2

/-- **The precision lemma of tex 3957**, with `v₂(r)` written as `multiplicity 2 r`. In a
commutative ring, `x ≡ y` modulo `2^p` with `p ≥ 1` implies `x^r ≡ y^r` modulo
`2^{p + v₂(r)}`. -/
theorem exAA_two_adic_pow_multiplicity {R : Type*} [CommRing R] (x y : R) (p r : ℕ) (hp : 1 ≤ p)
    (h : (2 : R) ^ p ∣ x - y) : (2 : R) ^ (p + multiplicity 2 r) ∣ x ^ r - y ^ r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hr.ne'
    have hm0 : m ≠ 0 := by
      rintro rfl
      simp at hm
    have hv : multiplicity 2 (2 ^ k * m) = k := by
      rw [Nat.multiplicity_mul (by positivity) hm0, Nat.multiplicity_prime_pow,
        multiplicity_eq_zero_of_not_dvd hm.not_two_dvd_nat, add_zero]
    rw [hv]
    exact exAA_two_pow_dvd_pow_sub_pow x y p k m hp h

/-- **The precision lemma of tex 3957.** In a commutative ring, `x ≡ y` modulo `2^p` with `p ≥ 1`
implies `x^r ≡ y^r` modulo `2^{p + v₂(r)}`, with `v₂(r) = padicValNat 2 r`. -/
theorem exAA_two_adic_pow {R : Type*} [CommRing R] (x y : R) (p r : ℕ) (hp : 1 ≤ p)
    (h : (2 : R) ^ p ∣ x - y) : (2 : R) ^ (p + padicValNat 2 r) ∣ x ^ r - y ^ r := by
  rw [Nat.padicValNat_def]
  exact exAA_two_adic_pow_multiplicity x y p r hp h

end Ising3D
