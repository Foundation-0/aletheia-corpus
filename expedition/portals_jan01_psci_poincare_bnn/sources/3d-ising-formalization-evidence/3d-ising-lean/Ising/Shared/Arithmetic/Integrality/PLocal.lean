import Ising.Shared.Foundations.Prelude

/-!
# The rationals with denominator prime to `p`
-/

namespace Ising3D

/-- The rationals whose denominator is prime to `p` (the localisation `ℤ_(p)`), as a subring
of `ℚ`. -/
def pLocal (p : ℕ) (hp : p.Prime) : Subring ℚ where
  carrier := {x | ¬ p ∣ x.den}
  mul_mem' := by
    intro a b ha hb h
    exact (hp.dvd_mul.mp (h.trans (Rat.mul_den_dvd a b))).elim ha hb
  one_mem' := by
    simp only [Set.mem_ofPred_eq, Rat.den_one]
    exact hp.not_dvd_one
  add_mem' := by
    intro a b ha hb h
    exact (hp.dvd_mul.mp (h.trans (Rat.add_den_dvd a b))).elim ha hb
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, Rat.den_zero]
    exact hp.not_dvd_one
  neg_mem' := by
    intro a ha
    simpa only [Set.mem_ofPred_eq, Rat.neg_den] using ha

/-- Membership in `ℤ_(p)`: the denominator is prime to `p`. -/
theorem mem_pLocal_iff {p : ℕ} (hp : p.Prime) {x : ℚ} : x ∈ pLocal p hp ↔ ¬ p ∣ x.den :=
  Iff.rfl

/-- If `k x` is an integer for some `k` prime to `p`, then `x ∈ ℤ_(p)`. -/
theorem mem_pLocal_of_natCast_mul_eq_intCast {p : ℕ} (hp : p.Prime) {x : ℚ} {k : ℕ} {z : ℤ}
    (hk : ¬ p ∣ k) (h : (k : ℚ) * x = z) : x ∈ pLocal p hp := by
  have hk0 : k ≠ 0 := by
    rintro rfl
    exact hk (dvd_zero p)
  have hx : x = Rat.divInt z k := by
    rw [← Rat.intCast_div_eq_divInt, Int.cast_natCast, eq_div_iff (by exact_mod_cast hk0),
      mul_comm, h]
  have hd : x.den ∣ k := by
    rw [hx]
    exact Int.natCast_dvd_natCast.mp (Rat.den_dvd z k)
  exact fun hpd ↦ hk (hpd.trans hd)

/-- `p^r / (r + 1) ∈ ℤ_(p)`: the `p`-adic valuation of `r + 1` is at most `r`. -/
theorem natCast_pow_div_succ_mem_pLocal {p : ℕ} (hp : p.Prime) (r : ℕ) :
    (p : ℚ) ^ r / ((r + 1 : ℕ) : ℚ) ∈ pLocal p hp := by
  obtain ⟨v, m, hm, hr⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := r + 1) (by omega) p hp.ne_one
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hm (dvd_zero p)
  have hv : v ≤ r := by
    have h1 : p ^ v ≤ r + 1 := by
      rw [hr]
      exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hm0)
    have h2 : v < p ^ v := Nat.lt_pow_self hp.one_lt
    omega
  apply mem_pLocal_of_natCast_mul_eq_intCast hp hm (z := ((p ^ (r - v) : ℕ) : ℤ))
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hm0' : (m : ℚ) ≠ 0 := by exact_mod_cast hm0
  rw [hr, ← Nat.sub_add_cancel hv]
  push_cast
  rw [Nat.add_sub_cancel, pow_add]
  field_simp

/-- If `p` does not divide the numerator of `c` and `z c / p ∈ ℤ_(p)` for an integer `z`, then
`p ∣ z`. -/
theorem dvd_of_intCast_mul_div_mem_pLocal {p : ℕ} (hp : p.Prime) {c : ℚ} {z : ℤ}
    (hc : ¬ (p : ℤ) ∣ c.num) (h : (z : ℚ) * c / (p : ℚ) ∈ pLocal p hp) : (p : ℤ) ∣ z := by
  set y : ℚ := (z : ℚ) * c / (p : ℚ) with hy
  have hyd : ¬ p ∣ y.den := h
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hcd : (c.den : ℚ) ≠ 0 := by exact_mod_cast c.den_nz
  have hyd0 : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_nz
  have key : z * c.num * y.den = y.num * c.den * p := by
    have h1 : (y.num : ℚ) = y * y.den := (Rat.mul_den_eq_num y).symm
    have h2 : (c.num : ℚ) = c * c.den := (Rat.mul_den_eq_num c).symm
    have : ((z * c.num * y.den : ℤ) : ℚ) = ((y.num * c.den * p : ℤ) : ℚ) := by
      push_cast
      rw [h1, h2, hy]
      field_simp
    exact_mod_cast this
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hdvd : (p : ℤ) ∣ z * c.num * y.den := ⟨y.num * c.den, by rw [key]; ring⟩
  rcases hpz.dvd_or_dvd hdvd with h3 | h3
  · rcases hpz.dvd_or_dvd h3 with h4 | h4
    · exact h4
    · exact absurd h4 hc
  · exact absurd (Int.natCast_dvd_natCast.mp h3) hyd

/-- A non-zero rational has numerator prime to some arbitrarily large prime. -/
theorem exists_prime_gt_not_dvd_num {c : ℚ} (hc : c ≠ 0) (N : ℕ) :
    ∃ p : ℕ, p.Prime ∧ N < p ∧ ¬ (p : ℤ) ∣ c.num := by
  obtain ⟨p, hle, hp⟩ := Nat.exists_infinite_primes (max N c.num.natAbs + 1)
  refine ⟨p, hp, by omega, fun hdvd ↦ ?_⟩
  have hnum : 0 < c.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hc)
  have hle' : p ≤ c.num.natAbs := Nat.le_of_dvd hnum (Int.ofNat_dvd_left.mp hdvd)
  omega

end Ising3D
