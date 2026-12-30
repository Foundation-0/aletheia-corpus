module

public import AbcConjecture.NumberFields.Vojta.TripleExponential.ProductFormula

@[expose] public section

namespace AbcNumberFields.V.Four

private lemma two_mul_le_two_pow (n : ℕ) : 2 * (n + 7) ≤ 2 ^ (n + 6) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [show n + 1 + 6 = n + 6 + 1 by omega, pow_succ]
    have : 1 ≤ 2 ^ (n + 6) := Nat.one_le_two_pow
    omega

private lemma two_mul_mul_le_pow {c E : ℕ} (hc : 2 ≤ c) (hE : 7 ≤ E) : 2 * c * E ≤ c ^ E := by
  obtain ⟨n, rfl⟩ : ∃ n, E = n + 7 := ⟨E - 7, by omega⟩
  have h1 : 2 ^ (n + 6) ≤ c ^ (n + 6) := Nat.pow_le_pow_left hc _
  have h2 := two_mul_le_two_pow n
  calc 2 * c * (n + 7) = c * (2 * (n + 7)) := by ring
    _ ≤ c * c ^ (n + 6) := Nat.mul_le_mul_left _ (h2.trans h1)
    _ = c ^ (n + 7) := by ring

private lemma pow_mul_pow_le {y c m E : ℕ} (hy : 2 ≤ y) (hc : 2 ≤ c) (hm : m ≤ c) (hE : 7 ≤ E) :
    (y ^ m * c) ^ E ≤ y ^ c ^ E := by
  have hy1 : 1 ≤ y := by omega
  have hcy : c ≤ y ^ c := (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hy c)
  calc (y ^ m * c) ^ E = y ^ (m * E) * c ^ E := by rw [mul_pow, pow_mul]
    _ ≤ y ^ (c * E) * (y ^ c) ^ E :=
        Nat.mul_le_mul (Nat.pow_le_pow_right hy1 (Nat.mul_le_mul_right _ hm))
          (Nat.pow_le_pow_left hcy E)
    _ = y ^ (2 * c * E) := by rw [← pow_mul, ← pow_add]; ring_nf
    _ ≤ y ^ c ^ E := Nat.pow_le_pow_right hy1 (two_mul_mul_le_pow hc hE)

private lemma leastPolyDominating_monotone (a : ℕ) : Monotone (fair a) := fun _ _ h =>
  Nat.pow_le_pow_left (by omega) _

private lemma seven_le_exponent (a : ℕ) : 7 ≤ (a + 10) ^ 2 :=
  (by norm_num : 7 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)

private lemma one_le_iterate_leastPolyDominating (a i b : ℕ) : 1 ≤ (fair a)^[i + 1] b := by
  rw [Function.iterate_succ_apply']
  exact Nat.one_le_pow _ _ (by omega)

private lemma leastPolyDominating_add_le (a b Q : ℕ) : fair a (b + Q) ≤ (Q + 2) ^ fair a b := by
  unfold fair
  have hle : a + (b + Q) + 2 ≤ (Q + 2) ^ 1 * (a + b + 2) := by rw [pow_one]; nlinarith
  exact (Nat.pow_le_pow_left hle _).trans
    (pow_mul_pow_le (by omega) (by omega) (by omega) (seven_le_exponent a))

private lemma leastPolyDominating_le_of_le_pow (a : ℕ) {x y M : ℕ} (hy : 2 ≤ y) (hM : 1 ≤ M) (hx : x ≤ y ^ M) :
    fair a x ≤ y ^ fair a M := by
  have hyM : 2 ≤ y ^ M := hy.trans (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ y) hM)
  have hle : a + y ^ M + 2 ≤ y ^ M * (a + M + 2) := by nlinarith
  calc fair a x ≤ fair a (y ^ M) := leastPolyDominating_monotone a hx
    _ = (a + y ^ M + 2) ^ (a + 10) ^ 2 := rfl
    _ ≤ (y ^ M * (a + M + 2)) ^ (a + 10) ^ 2 := Nat.pow_le_pow_left hle _
    _ ≤ y ^ fair a M := pow_mul_pow_le hy (by omega) (by omega) (seven_le_exponent a)

theorem polyDominatingIterateGrowth_holds : PolyDominatingIterateGrowth := by
  intro a i b Q
  induction i with
  | zero => simpa using leastPolyDominating_add_le a b Q
  | succ i ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (fair a) (i + 1) b]
    exact leastPolyDominating_le_of_le_pow a (by omega) (one_le_iterate_leastPolyDominating a i b) ih

end AbcNumberFields.V.Four
