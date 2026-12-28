import ContextualityWignerMagic.MagicDistillation

/-!
# The thresholds and the crossover are irrational

No rational error rate in `(0, 1/2)` is a fixed point of either map, and no rational error rate
equalises the two maps. Rational brackets are therefore the sharpest possible rational statements.
-/

namespace ContextualityWignerMagic

private theorem den_dvd {q : Rat} {j k m : Nat}
    (h : (q.den ^ j : Nat) ∣ k * q.num.natAbs ^ m) : q.den ^ j ∣ k := by
  have h1 : Nat.Coprime q.den q.num.natAbs := Nat.Coprime.symm q.reduced
  exact Nat.Coprime.dvd_of_dvd_mul_right (Nat.Coprime.pow j m h1) h

private theorem den_ne_one {q : Rat} (h0 : 0 < q) (h1 : q < 1) : q.den ≠ 1 := by
  intro e
  have h := rat_mul_den q
  rw [e] at h
  have h2 : q = (q.num : Rat) := by rw [← h]; simp
  rw [h2] at h0 h1
  have a := Rat.intCast_pos.mp h0
  have b : ((q.num : Int) : Rat) < ((1 : Int) : Rat) := h1
  have := Rat.intCast_lt_intCast.mp b
  omega

private theorem sq_dvd_small {d k : Nat} (hd : d ≠ 1) (hz : d ≠ 0) (hk : k = 5 ∨ k = 7)
    (h : d ^ 2 ∣ k) : False := by
  have h1 : d ^ 2 ≤ k := Nat.le_of_dvd (by omega) h
  have h2 : d < 3 := by
    rcases Nat.lt_or_ge d 3 with h3 | h3
    · exact h3
    · have := Nat.pow_le_pow_left h3 2; omega
  have h3 : d = 2 := by omega
  subst h3
  rcases hk with e | e <;> subst e <;> exact absurd h (by decide)

/-- Transfer a cleared integer divisibility to natural numbers. -/
private theorem nat_dvd {d k m : Nat} {n x : Int}
    (h : (k : Int) * n ^ m = (d : Int) * x) : d ∣ k * n.natAbs ^ m := by
  have h1 := congrArg Int.natAbs h
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast, Int.natAbs_natCast] at h1
  exact ⟨x.natAbs, h1⟩

theorem sextic_ne_zero {t : Rat} (h0 : 0 < t) (h1 : t < 1) : sextic (t ^ 2) ≠ 0 := by
  intro h
  have hb := rat_mul_den t
  have key : ((t.num ^ 12 : Int) : Rat) = (((t.den : Int) * -((t.den : Int) ^ 11
      + t.num ^ 2 * (t.den : Int) ^ 9 + t.num ^ 4 * (t.den : Int) ^ 7
      - 14 * t.num ^ 6 * (t.den : Int) ^ 5 + t.num ^ 8 * (t.den : Int) ^ 3
      + t.num ^ 10 * (t.den : Int)) : Int) : Rat) := by
    simp only [Rat.intCast_mul, Rat.intCast_neg, Rat.intCast_add, Rat.intCast_sub,
      Rat.intCast_pow, Rat.intCast_natCast, Rat.intCast_ofNat]
    rw [← hb]
    unfold sextic at h
    generalize (t.den : Rat) = d
    have e : (t * d) ^ 12 - d * -(d ^ 11 + (t * d) ^ 2 * d ^ 9 + (t * d) ^ 4 * d ^ 7
        - 14 * (t * d) ^ 6 * d ^ 5 + (t * d) ^ 8 * d ^ 3 + (t * d) ^ 10 * d)
        = d ^ 12 * (1 + t ^ 2 + (t ^ 2) ^ 2 - 14 * (t ^ 2) ^ 3 + (t ^ 2) ^ 4 + (t ^ 2) ^ 5
          + (t ^ 2) ^ 6) := by grind
    rw [h] at e; grind
  have k2 := Rat.intCast_inj.mp key
  have k3 : t.den ∣ 1 * t.num.natAbs ^ 12 := nat_dvd (k := 1) (by rw [← k2]; simp)
  have k4 : t.den ^ 1 ∣ 1 := den_dvd (j := 1) (by simpa using k3)
  exact den_ne_one h0 h1 (by simpa using k4)

theorem crossSextic_ne_zero {t : Rat} (h0 : 0 < t) (h1 : t < 1) : crossSextic (t ^ 2) ≠ 0 := by
  intro h
  have hb := rat_mul_den t
  have key : ((5 * t.num ^ 12 : Int) : Rat) = (((t.den : Int) ^ 2 * (10 * (t.den : Int) ^ 10
      + 18 * t.num ^ 2 * (t.den : Int) ^ 8 - 19 * t.num ^ 4 * (t.den : Int) ^ 6
      - 56 * t.num ^ 6 * (t.den : Int) ^ 4 - 18 * t.num ^ 8 * (t.den : Int) ^ 2
      - 10 * t.num ^ 10) : Int) : Rat) := by
    simp only [Rat.intCast_mul, Rat.intCast_add, Rat.intCast_sub,
      Rat.intCast_pow, Rat.intCast_natCast, Rat.intCast_ofNat]
    rw [← hb]
    unfold crossSextic at h
    generalize (t.den : Rat) = d
    have e : 5 * (t * d) ^ 12 - d ^ 2 * (10 * d ^ 10 + 18 * (t * d) ^ 2 * d ^ 8
        - 19 * (t * d) ^ 4 * d ^ 6 - 56 * (t * d) ^ 6 * d ^ 4 - 18 * (t * d) ^ 8 * d ^ 2
        - 10 * (t * d) ^ 10)
        = -d ^ 12 * (10 + 18 * t ^ 2 - 19 * (t ^ 2) ^ 2 - 56 * (t ^ 2) ^ 3 - 18 * (t ^ 2) ^ 4
          - 10 * (t ^ 2) ^ 5 - 5 * (t ^ 2) ^ 6) := by grind
    rw [h] at e; grind
  have k2 := Rat.intCast_inj.mp key
  have k3 : t.den ^ 2 ∣ 5 * t.num.natAbs ^ 12 :=
    nat_dvd (k := 5) (by rw [Int.natCast_pow]; exact k2)
  exact sq_dvd_small (den_ne_one h0 h1) t.den_nz (Or.inl rfl) (den_dvd k3)

theorem seven_sq_ne_three {t : Rat} (h0 : 0 < t) (h1 : t < 1) : 7 * t ^ 2 ≠ 3 := by
  intro h
  have hb := rat_mul_den t
  have key : ((7 * t.num ^ 2 : Int) : Rat) = (((t.den : Int) ^ 2 * 3 : Int) : Rat) := by
    simp only [Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_natCast, Rat.intCast_ofNat]
    rw [← hb]
    generalize (t.den : Rat) = d
    have e : 7 * (t * d) ^ 2 = d ^ 2 * (7 * t ^ 2) := by grind
    rw [e, h]
  have k2 := Rat.intCast_inj.mp key
  have k3 : t.den ^ 2 ∣ 7 * t.num.natAbs ^ 2 :=
    nat_dvd (k := 7) (by rw [Int.natCast_pow]; exact k2)
  exact sq_dvd_small (den_ne_one h0 h1) t.den_nz (Or.inr rfl) (den_dvd k3)

private theorem theta_range {p : Rat} (h0 : 0 < p) (h1 : p < 1 / 2) :
    0 < 1 - 2 * p ∧ 1 - 2 * p < 1 := ⟨by grind, by grind⟩

/-- The 15-to-1 map has no rational fixed point in `(0, 1/2)`. -/
theorem no_rational_fixed15 {p : Rat} (h0 : 0 < p) (h1 : p < 1 / 2) : pout15 p ≠ p := by
  intro e
  obtain ⟨a, b⟩ := theta_range h0 h1
  have hs := sextic_ne_zero a b
  have n1 := expand15_iff h0 h1
  have n2 := contract15_iff h0 h1
  rw [e] at n1 n2
  grind

/-- The 5-to-1 map has no rational fixed point in `(0, 1/2)`. -/
theorem no_rational_fixed5 {p : Rat} (h0 : 0 < p) (h1 : p < 1 / 2) : pout5 p ≠ p := by
  intro e
  obtain ⟨a, b⟩ := theta_range h0 h1
  have hs := seven_sq_ne_three a b
  have n1 := expand5_iff h0 h1
  have n2 := contract5_iff h0 h1
  rw [e] at n1 n2
  generalize 7 * (1 - 2 * p) ^ 2 = X at hs n1 n2
  grind

/-- No rational error rate in `(0, 1/2)` equalises the two maps. -/
theorem no_rational_crossover {p : Rat} (h0 : 0 < p) (h1 : p < 1 / 2) : pout15 p ≠ pout5 p := by
  intro e
  obtain ⟨a, b⟩ := theta_range h0 h1
  have hs := crossSextic_ne_zero a b
  have n := crossover_iff h0 h1
  rw [e] at n
  grind

end ContextualityWignerMagic
