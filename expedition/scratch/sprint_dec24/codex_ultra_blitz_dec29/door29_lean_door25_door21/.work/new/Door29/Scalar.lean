import Door29.Torus

/-! A scalar cancellation argument that also applies to nonreduced rings. -/
namespace Door21.Torus.Transfer
open Lean.Grind Semiring CommSemiring
attribute [local instance] Semiring.natCast

theorem coprime_prime {q c : Nat} (hp : Prime q) (hc : ¬ q ∣ c) :
    Nat.gcd c q = 1 := by
  obtain ⟨k, he⟩ := Nat.gcd_dvd_right c q
  have hq : q ∣ Nat.gcd c q * k := he ▸ Nat.dvd_refl q
  have hn : ¬ q ∣ Nat.gcd c q := fun h => hc (Nat.dvd_trans h (Nat.gcd_dvd_left c q))
  have hd := (hp.2 _ _ hq).resolve_left hn
  have hk : 0 < k := by
    have := hp.1
    by_cases hz : k = 0
    · rw [hz, Nat.mul_zero] at he
      omega
    · omega
  apply Nat.eq_one_of_dvd_one
  apply (Nat.mul_dvd_mul_iff_right hk).mp
  rw [Nat.one_mul, ← he]
  exact hd

theorem gcd_ann {R : Type} [CommRing R] (a b : Nat) (z : R)
    (ha : Nat.cast a * z = 0) (hb : Nat.cast b * z = 0) :
    Nat.cast (Nat.gcd a b) * z = 0 := by
  induction a, b using Nat.gcd.induction with
  | H0 b => rw [Nat.gcd_zero_left]; exact hb
  | H1 a b _ ih =>
    rw [Nat.gcd_rec]
    apply ih _ ha
    have h := congrArg (fun k : Nat => Nat.cast k * z) (Nat.mod_add_div b a)
    change Nat.cast (b % a + a * (b / a)) * z = Nat.cast b * z at h
    have e : (Nat.cast (b % a + a * (b / a)) : R) =
        Nat.cast (b % a) + Nat.cast a * Nat.cast (b / a) := by
      exact (Semiring.natCast_add (α := R) (b % a) (a * (b / a))).trans (congrArg (fun t : R => Nat.cast (b % a) + t)
        (natCast_mul a (b / a)))
    rw [e, right_distrib, mul_comm (Nat.cast a),
      mul_assoc, ha, mul_zero, add_zero, hb] at h
    exact h

/-- A q-th power equal to a scalar prime to q cannot annihilate a
    nonzero element, even when other elements of the algebra are nilpotent. -/
theorem scalar_ann {q : Nat} {R : Type} [CommRing R] [IsCharP R q]
    (hp : Prime q) {c : Nat} (hc : ¬ q ∣ c) {u z : R}
    (hu : u ^ q = Nat.cast c) (hz : u*z = 0) : z = 0 := by
  have ha : Nat.cast c * z = 0 := by
    rw [← hu]
    have h := hp.1
    cases q with
    | zero => omega
    | succ k => rw [pow_succ, mul_assoc, hz, mul_zero]
  have hb : Nat.cast q * z = 0 := by
    rw [(IsCharP.natCast_eq_zero_iff q q).mpr (Nat.mod_self q), zero_mul]
  have ht := gcd_ann c q z ha hb
  rwa [coprime_prime hp hc, natCast_one, one_mul] at ht

end Door21.Torus.Transfer
