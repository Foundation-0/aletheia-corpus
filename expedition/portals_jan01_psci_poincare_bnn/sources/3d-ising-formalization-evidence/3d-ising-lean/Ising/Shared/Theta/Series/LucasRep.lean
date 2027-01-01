import Ising.Shared.Theta.Series.Definitions

/-!
# Stages A6-A7: arithmetic of the residue classes `±r` modulo `4d`

Elementary arithmetic used by the Lucas extraction (`ThetaTowerLucas.lean`, stage A6) and by
the residue-class decomposition (`ThetaTowerDecomp.lean`, stage A7) of the characteristic-two
field theorem (see `ThetaTowerDefs.lean`). Throughout `d = 2ⁿ`, the modulus is `4d = 2^{n+2}`,
and `R_n = thetaTowerOdd n` is the set of odd numbers below `2d`.

* `thetaTowerLucas_zmod_iff`: the condition `m ≡ ±r (mod M)` in `ZMod M` (as it appears in
  `thetaTowerTheta` and `thetaTowerK`) is the divisibility `M ∣ m - r ∨ M ∣ m + r` in `ℤ`.
* `thetaTowerLucas_sq_dvd_iff` (**residue lemma**): for odd integers `a`, `b`,
  `2^{n+3} ∣ a² - b²` iff `2^{n+2} ∣ a - b` or `2^{n+2} ∣ a + b` (the two factors of
  `a² - b²` are even and exactly one of them is `≡ 2 (mod 4)`).
* `thetaTowerLucas_residue`: with `e_m = (m² - 1)/8`, `m ≡ ±r (mod 4d)` iff
  `e_m ≡ e_r (mod d)`.
* `thetaTowerLucas_rep_iff`: an element `r` of `R_n` satisfies `m ≡ ±r (mod 4d)` iff it is the
  representative `ρ(m) = thetaTowerRep n m`; `thetaTowerLucas_rep_mem_iff`: `ρ(m) ∈ R_n` iff
  `m` is odd; `thetaTowerLucas_rep_le`, `thetaTowerLucas_rep_sq_dvd`: `ρ(m) ≤ m` and
  `8d ∣ m² - ρ(m)²` for odd `m`.
-/

namespace Ising3D

/-- The condition `m ≡ ±r (mod M)` of the theta series and of the products `K_r`, stated in
`ZMod M`, is the divisibility `M ∣ m - r ∨ M ∣ m + r` in `ℤ`. -/
theorem thetaTowerLucas_zmod_iff (M m r : ℕ) :
    ((m : ZMod M) = ((r : ℤ) : ZMod M) ∨ (m : ZMod M) = -((r : ℤ) : ZMod M)) ↔
      ((M : ℤ) ∣ (m : ℤ) - r ∨ (M : ℤ) ∣ (m : ℤ) + r) := by
  have h1 : (m : ZMod M) = ((m : ℤ) : ZMod M) := (Int.cast_natCast m).symm
  rw [h1, ← Int.cast_neg, ZMod.intCast_eq_intCast_iff_dvd_sub,
    ZMod.intCast_eq_intCast_iff_dvd_sub, ← dvd_neg (b := (r : ℤ) - m), neg_sub,
    ← dvd_neg (b := -(r : ℤ) - m), show -(-(r : ℤ) - m) = (m : ℤ) + r by ring]

/-- **Residue lemma**: for odd integers `a`, `b`, `2^{n+3} ∣ a² - b²` iff `2^{n+2} ∣ a - b` or
`2^{n+2} ∣ a + b`: the factors `a - b`, `a + b` are even and exactly one of the halves is odd. -/
theorem thetaTowerLucas_sq_dvd_iff (n : ℕ) (a b : ℤ) (ha : Odd a) (hb : Odd b) :
    (2 : ℤ) ^ (n + 3) ∣ a ^ 2 - b ^ 2 ↔
      ((2 : ℤ) ^ (n + 2) ∣ a - b ∨ (2 : ℤ) ^ (n + 2) ∣ a + b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  constructor
  · intro h
    have h1 : (2 : ℤ) ^ (n + 1) ∣ (x - y) * (x + y + 1) := by
      have h2 : (2 * x + 1) ^ 2 - (2 * y + 1) ^ 2 = 2 ^ 2 * ((x - y) * (x + y + 1)) := by ring
      rw [h2, show n + 3 = 2 + (n + 1) by omega, pow_add] at h
      exact (mul_dvd_mul_iff_left (by norm_num)).mp h
    rcases Int.even_or_odd (x - y) with he | ho
    · have ho : Odd (x + y + 1) := by
        rw [show x + y + 1 = (x - y) + (2 * y + 1) by ring]
        exact he.add_odd (odd_two_mul_add_one y)
      have hc : IsCoprime ((2 : ℤ) ^ (n + 1)) (x + y + 1) :=
        (Int.isCoprime_two_left.mpr ho).pow_left
      obtain ⟨c, hc⟩ := hc.dvd_of_dvd_mul_right h1
      exact Or.inl ⟨c, by rw [pow_succ]; linear_combination 2 * hc⟩
    · have hc : IsCoprime ((2 : ℤ) ^ (n + 1)) (x - y) :=
        (Int.isCoprime_two_left.mpr ho).pow_left
      obtain ⟨c, hc⟩ := hc.dvd_of_dvd_mul_left h1
      exact Or.inr ⟨c, by rw [pow_succ]; linear_combination 2 * hc⟩
  · rintro (⟨c, hc⟩ | ⟨c, hc⟩)
    · exact ⟨c * (x + y + 1), by rw [pow_succ]; linear_combination (2 * (x + y + 1)) * hc⟩
    · exact ⟨c * (x - y), by rw [pow_succ]; linear_combination (2 * (x - y)) * hc⟩

/-- For odd `r`, `r² = 8 e_r + 1` with `e_r = (r² - 1)/8` (the division is exact). -/
theorem thetaTowerLucas_sq_odd (r : ℕ) (hr : Odd r) : r ^ 2 = 8 * ((r ^ 2 - 1) / 8) + 1 := by
  obtain ⟨s, rfl⟩ := hr
  obtain ⟨c, hc⟩ := Nat.even_mul_succ_self s
  have h : (2 * s + 1) ^ 2 = 8 * c + 1 := by
    rw [show (2 * s + 1) ^ 2 = 4 * (s * (s + 1)) + 1 by ring, hc]
    ring
  rw [h]
  omega

/-- A natural number whose square is `8e + 1` is odd. -/
theorem thetaTowerLucas_odd_of_sq {m e : ℕ} (hm : m ^ 2 = 8 * e + 1) : Odd m := by
  rcases Nat.even_or_odd m with ⟨t, rfl⟩ | h
  · exfalso
    have h1 : (t + t) ^ 2 = 2 * (2 * t ^ 2) := by ring
    omega
  · exact h

/-- **Residue lemma for the exponents** `e_m = (m² - 1)/8`: for odd `r` and `m² = 8e + 1`,
`m ≡ ±r (mod 4d)` iff `e ≡ e_r (mod d)`, `d = 2ⁿ`. -/
theorem thetaTowerLucas_residue (n m r e : ℕ) (hr : Odd r) (hm : m ^ 2 = 8 * e + 1) :
    (((2 ^ (n + 2) : ℕ) : ℤ) ∣ (m : ℤ) - r ∨ ((2 ^ (n + 2) : ℕ) : ℤ) ∣ (m : ℤ) + r) ↔
      e % 2 ^ n = ((r ^ 2 - 1) / 8) % 2 ^ n := by
  have hmo : Odd m := thetaTowerLucas_odd_of_sq hm
  have hr2 := thetaTowerLucas_sq_odd r hr
  generalize (r ^ 2 - 1) / 8 = f at hr2 ⊢
  have h1 : (m : ℤ) ^ 2 - (r : ℤ) ^ 2 = 2 ^ 3 * ((e : ℤ) - f) := by
    have h2 : (m : ℤ) ^ 2 = 8 * e + 1 := by exact_mod_cast hm
    have h3 : (r : ℤ) ^ 2 = 8 * f + 1 := by exact_mod_cast hr2
    rw [h2, h3]
    ring
  have h4 := Nat.modEq_iff_dvd (n := 2 ^ n) (a := f) (b := e)
  rw [Nat.ModEq] at h4
  rw [eq_comm, h4]
  push_cast
  rw [← thetaTowerLucas_sq_dvd_iff n m r (by exact_mod_cast hmo) (by exact_mod_cast hr), h1,
    show n + 3 = 3 + n by omega, pow_add, mul_dvd_mul_iff_left (by norm_num)]

/-- The representative `ρ(m)` lies in `R_n` exactly when `m` is odd. -/
theorem thetaTowerLucas_rep_mem_iff (n m : ℕ) :
    thetaTowerRep n m ∈ thetaTowerOdd n ↔ m % 2 = 1 := by
  have hD : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
  have hD' : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have hpos : 0 < 2 ^ n := by positivity
  have ht : m % 2 ^ (n + 2) < 2 ^ (n + 2) := Nat.mod_lt _ (by positivity)
  have hodd : (m % 2 ^ (n + 2)) % 2 = m % 2 :=
    Nat.mod_mod_of_dvd _ (dvd_pow_self 2 (by omega))
  rw [thetaTowerOdd, Finset.mem_filter, Finset.mem_range, thetaTowerRep, Nat.odd_iff]
  generalize m % 2 ^ (n + 2) = t at *
  split_ifs with h <;> omega

/-- The representative of an odd number lies in `R_n`. -/
theorem thetaTowerLucas_rep_mem (n m : ℕ) (hm : Odd m) :
    thetaTowerRep n m ∈ thetaTowerOdd n :=
  (thetaTowerLucas_rep_mem_iff n m).mpr (Nat.odd_iff.mp hm)

/-- The elements of `R_n` are odd. -/
theorem thetaTowerLucas_odd_of_mem {n r : ℕ} (hr : r ∈ thetaTowerOdd n) : Odd r := by
  rw [thetaTowerOdd, Finset.mem_filter] at hr
  exact hr.2

/-- `ρ(m) ≤ m`. -/
theorem thetaTowerLucas_rep_le (n m : ℕ) : thetaTowerRep n m ≤ m := by
  have hD : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
  have ht : m % 2 ^ (n + 2) ≤ m := Nat.mod_le _ _
  rw [thetaTowerRep]
  generalize m % 2 ^ (n + 2) = t at *
  split_ifs with h <;> omega

/-- **Uniqueness of the representative**: an element `r` of `R_n` satisfies `m ≡ ±r (mod 4d)`
iff `r = ρ(m)`. -/
theorem thetaTowerLucas_rep_iff (n m r : ℕ) (hr : r ∈ thetaTowerOdd n) :
    (((2 ^ (n + 2) : ℕ) : ℤ) ∣ (m : ℤ) - r ∨ ((2 ^ (n + 2) : ℕ) : ℤ) ∣ (m : ℤ) + r) ↔
      r = thetaTowerRep n m := by
  rw [thetaTowerOdd, Finset.mem_filter, Finset.mem_range, Nat.odd_iff] at hr
  have hD : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
  have ht : m % 2 ^ (n + 2) < 2 ^ (n + 2) := Nat.mod_lt _ (by positivity)
  have hm := Nat.div_add_mod m (2 ^ (n + 2))
  rw [thetaTowerRep]
  generalize m % 2 ^ (n + 2) = t at *
  generalize m / 2 ^ (n + 2) = q at *
  generalize 2 ^ (n + 2) = M at *
  generalize 2 ^ (n + 1) = D at *
  have hmZ : (m : ℤ) = (M : ℤ) * q + t := by exact_mod_cast hm.symm
  constructor
  · rintro (h | h)
    · have h1 : (M : ℤ) ∣ (t : ℤ) - r := by
        rw [show (t : ℤ) - r = (m : ℤ) - r - (M : ℤ) * q by rw [hmZ]; ring]
        exact dvd_sub h (dvd_mul_right _ _)
      have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; omega)
      have h3 : t ≤ D := by omega
      simp only [h3, ↓reduceIte]
      omega
    · have h1 : (M : ℤ) ∣ (t : ℤ) + r - M := by
        rw [show (t : ℤ) + r - M = (m : ℤ) + r - (M : ℤ) * (q + 1) by rw [hmZ]; ring]
        exact dvd_sub h (dvd_mul_right _ _)
      have h2 := Int.eq_zero_of_abs_lt_dvd h1 (by rw [abs_lt]; omega)
      have h3 : ¬ t ≤ D := by omega
      simp only [h3, ↓reduceIte]
      omega
  · intro h
    split_ifs at h with h1
    · exact Or.inl ⟨q, by rw [hmZ, h]; ring⟩
    · refine Or.inr ⟨q + 1, ?_⟩
      have h2 : (r : ℤ) = (M : ℤ) - t := by omega
      rw [hmZ, h2]
      ring

/-- For odd `m`, `8d ∣ m² - ρ(m)²`, `d = 2ⁿ`. -/
theorem thetaTowerLucas_rep_sq_dvd (n m : ℕ) (hm : Odd m) :
    8 * 2 ^ n ∣ m ^ 2 - thetaTowerRep n m ^ 2 := by
  have hmem := thetaTowerLucas_rep_mem n m hm
  have h1 := (thetaTowerLucas_rep_iff n m _ hmem).mpr rfl
  push_cast at h1
  rw [← thetaTowerLucas_sq_dvd_iff n m _ (by exact_mod_cast hm)
    (by exact_mod_cast thetaTowerLucas_odd_of_mem hmem)] at h1
  have h2 : thetaTowerRep n m ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left (thetaTowerLucas_rep_le n m) 2
  rw [← Int.natCast_dvd_natCast, Nat.cast_sub h2]
  push_cast
  rw [show (8 : ℤ) * 2 ^ n = 2 ^ (n + 3) by ring]
  exact h1

end Ising3D
