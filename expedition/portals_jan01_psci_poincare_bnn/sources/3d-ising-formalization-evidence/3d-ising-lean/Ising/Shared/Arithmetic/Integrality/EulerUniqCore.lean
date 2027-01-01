import Ising.Shared.Arithmetic.Integrality.PLocal

/-!
# The core of Euler uniqueness: a minimal counterexample and a large prime
-/

namespace Ising3D

/-- For a prime `p` and `s < p`, the binomial coefficient `(p m + s).choose s` is `≡ 1 (mod p)`
(Lucas' theorem). -/
theorem choose_mul_add_self_modEq_one {p : ℕ} (hp : p.Prime) {s : ℕ} (hs : s < p) (m : ℕ) :
    (((p * m + s).choose s : ℕ) : ℤ) ≡ 1 [ZMOD p] := by
  have := Fact.mk hp
  have h := Choose.choose_modEq_choose_mod_mul_choose_div (n := p * m + s) (k := s) (p := p)
  have h1 : (p * m + s) % p = s := by
    rw [Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hs
  have h2 : (p * m + s) / p = m := by
    rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hs, add_zero]
  rw [h1, h2, Nat.mod_eq_of_lt hs, Nat.div_eq_of_lt hs] at h
  simpa using h

/-- The core step of Euler uniqueness: if `j, k ≤ a`, `0 < a` and `c b j k = 0` for all `b < a`,
then `c a j k = 0`. The proof picks a large prime `p` not dividing the numerator of `c a j k` and
reads the finite-difference relation at `(p j, p k)` centred at `-p a` modulo `ℤ_(p)`. -/
theorem eq_zero_of_evenDiff_of_dwork_of_le (c : ℕ → ℕ → ℕ → ℚ) (s : ℕ)
    (hdiff : ∀ (j k : ℕ) (x : ℤ), ∑ i ∈ Finset.range (j + k + s + 1),
      (-1 : ℚ) ^ i * ((j + k + s).choose i : ℚ) * c (x + (i : ℤ)).natAbs j k = 0)
    (hunit : ∀ (p : ℕ) (hp : p.Prime) (a j k : ℕ), ¬ p ∣ a → c a j k ∈ pLocal p hp)
    (hdwork : ∀ (p : ℕ) (hp : p.Prime) (a j k : ℕ),
      c (p * a) (p * j) (p * k) - c a j k / (p : ℚ) ∈ pLocal p hp)
    {a j k : ℕ} (ha : 0 < a) (hja : j ≤ a) (hka : k ≤ a) (hmin : ∀ b < a, c b j k = 0) :
    c a j k = 0 := by
  by_contra hv
  obtain ⟨p, hp, hps, hpv⟩ := exists_prime_gt_not_dvd_num hv (s + 2)
  have hp0 : 0 < p := hp.pos
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = p * j + p * k + s := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f : ℕ → ℚ, f = fun i ↦ (-1 : ℚ) ^ i * (M.choose i : ℚ) *
      c (-((p * a : ℕ) : ℤ) + (i : ℤ)).natAbs (p * j) (p * k) := ⟨_, rfl⟩
  have hsum : ∑ i ∈ Finset.range (M + 1), f i = 0 := by
    rw [hf, hM]
    exact hdiff (p * j) (p * k) _
  have hgen : ∀ i ∈ Finset.range (M + 1), i ≠ 0 → i ≠ 2 * p * a → f i ∈ pLocal p hp := by
    intro i hi hi0 hi2
    have hiM : i ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [hf]
    refine mul_mem (mul_mem (pow_mem (neg_mem (one_mem _)) _) (natCast_mem _ _)) ?_
    by_cases hpi : p ∣ i
    · obtain ⟨i', rfl⟩ := hpi
      have hi'1 : 1 ≤ i' := by
        rcases Nat.eq_zero_or_pos i' with h | h
        · simp [h] at hi0
        · exact h
      have hi'jk : i' ≤ j + k := by
        by_contra h
        push Not at h
        have : p * (j + k + 1) ≤ p * i' := Nat.mul_le_mul_left p h
        nlinarith
      have hi'2 : i' ≠ 2 * a := by
        rintro rfl
        exact hi2 (by ring)
      have hnat : (-((p * a : ℕ) : ℤ) + ((p * i' : ℕ) : ℤ)).natAbs =
          p * ((i' : ℤ) - a).natAbs := by
        push_cast
        rw [show -((p : ℤ) * a) + p * i' = p * ((i' : ℤ) - a) by ring, Int.natAbs_mul]
        simp
      have hb : ((i' : ℤ) - a).natAbs < a := by omega
      have h := hdwork p hp (((i' : ℤ) - a).natAbs) j k
      rw [hmin _ hb, zero_div, sub_zero] at h
      rw [hnat]
      exact h
    · apply hunit
      intro hdvd
      apply hpi
      have h1 : (p : ℤ) ∣ -((p * a : ℕ) : ℤ) + (i : ℤ) := Int.natCast_dvd.mpr hdvd
      have h2 : (p : ℤ) ∣ -((p * a : ℕ) : ℤ) := by
        rw [dvd_neg]
        exact_mod_cast Dvd.intro a rfl
      exact_mod_cast (dvd_add_right h2).mp h1
  obtain ⟨y, hy⟩ : ∃ y : ℚ, y = c (p * a) (p * j) (p * k) := ⟨_, rfl⟩
  have hf0 : f 0 = y := by simp [hf, hy, Int.natAbs_mul]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr (Nat.succ_pos M)), hf0] at hsum
  have hdw : y - c a j k / (p : ℚ) ∈ pLocal p hp := hy ▸ hdwork p hp a j k
  by_cases hdiag : j = a ∧ k = a
  · obtain ⟨hj, hk⟩ := hdiag
    have h2mem : 2 * p * a ∈ (Finset.range (M + 1)).erase 0 := by
      rw [Finset.mem_erase, Finset.mem_range]
      refine ⟨by positivity, ?_⟩
      rw [hM, hj, hk]
      nlinarith
    rw [← Finset.add_sum_erase _ _ h2mem] at hsum
    have hf2 : f (2 * p * a) = (M.choose (2 * p * a) : ℚ) * y := by
      rw [hf, hy]
      dsimp only
      have h : (-((p * a : ℕ) : ℤ) + ((2 * p * a : ℕ) : ℤ)) = ((p * a : ℕ) : ℤ) := by
        push_cast
        ring
      rw [h, Int.natAbs_natCast, Even.neg_one_pow ⟨p * a, by ring⟩, one_mul]
    have hR : ∑ i ∈ ((Finset.range (M + 1)).erase 0).erase (2 * p * a), f i ∈ pLocal p hp :=
      sum_mem fun i hi ↦ hgen i (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hi))
        (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hi)) (Finset.ne_of_mem_erase hi)
    obtain ⟨C, hC⟩ : ∃ C : ℕ, C = M.choose (2 * p * a) := ⟨_, rfl⟩
    rw [hf2, ← hC] at hsum
    have h1 : (((1 + C : ℕ) : ℤ) : ℚ) * c a j k / (p : ℚ) ∈ pLocal p hp := by
      have heq : (((1 + C : ℕ) : ℤ) : ℚ) * c a j k / (p : ℚ) =
          (1 + (C : ℚ)) * y - (1 + (C : ℚ)) * (y - c a j k / (p : ℚ)) := by
        push_cast
        ring
      rw [heq]
      refine sub_mem ?_ (mul_mem (add_mem (one_mem _) (natCast_mem _ _)) hdw)
      have hyC : (1 + (C : ℚ)) * y =
          -∑ i ∈ ((Finset.range (M + 1)).erase 0).erase (2 * p * a), f i := by
        linarith
      rw [hyC]
      exact neg_mem hR
    have hdvd := dvd_of_intCast_mul_div_mem_pLocal hp hpv h1
    have hCmod := choose_mul_add_self_modEq_one hp (show s < p by omega) (2 * a)
    have hCeq : C = (p * (2 * a) + s).choose s := by
      rw [hC, hM, hj, hk, show p * a + p * a + s = 2 * p * a + s by ring, Nat.choose_symm_add]
      congr 1
      ring
    rw [← hCeq] at hCmod
    have h2 : (p : ℤ) ∣ 2 := by
      have h3 := Int.ModEq.dvd hCmod.symm
      have h4 : (2 : ℤ) = ((1 + C : ℕ) : ℤ) - ((C : ℤ) - 1) := by
        push_cast
        ring
      rw [h4]
      exact dvd_sub hdvd h3
    have := Int.le_of_dvd two_pos h2
    omega
  · have hR : ∑ i ∈ (Finset.range (M + 1)).erase 0, f i ∈ pLocal p hp := by
      refine sum_mem fun i hi ↦ hgen i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi) ?_
      rintro rfl
      have hlt := Finset.mem_range.mp (Finset.mem_of_mem_erase hi)
      have h1 : j + k + 1 ≤ 2 * a := by omega
      have h2 : p * (j + k + 1) ≤ p * (2 * a) := Nat.mul_le_mul_left p h1
      rw [hM] at hlt
      nlinarith
    have h1 : ((1 : ℤ) : ℚ) * c a j k / (p : ℚ) ∈ pLocal p hp := by
      have heq : ((1 : ℤ) : ℚ) * c a j k / (p : ℚ) = y - (y - c a j k / (p : ℚ)) := by
        push_cast
        ring
      rw [heq]
      refine sub_mem ?_ hdw
      have hy' : y = -∑ i ∈ (Finset.range (M + 1)).erase 0, f i := by linarith
      rw [hy']
      exact neg_mem hR
    have hdvd := dvd_of_intCast_mul_div_mem_pLocal hp hpv h1
    have h1p := Int.eq_one_of_dvd_one (by positivity) hdvd
    exact hp.one_lt.ne' (by exact_mod_cast h1p)

/-- Let `c : ℕ³ → ℚ` be symmetric, vanish when its first argument is `0`, and satisfy:
for all `j, k` the even extension of `x ↦ c x j k` is annihilated by the `(j + k + s)`-th finite
difference; `c a j k ∈ ℤ_(p)` when `p ∤ a`; and `c (p a) (p j) (p k) - c a j k / p ∈ ℤ_(p)`.
Then `c = 0`. -/
theorem eq_zero_of_symm_of_evenDiff_of_dwork (c : ℕ → ℕ → ℕ → ℚ) (s : ℕ)
    (hsymm₁ : ∀ a j k, c a j k = c j a k) (hsymm₂ : ∀ a j k, c a j k = c a k j)
    (hplane : ∀ j k, c 0 j k = 0)
    (hdiff : ∀ (j k : ℕ) (x : ℤ), ∑ i ∈ Finset.range (j + k + s + 1),
      (-1 : ℚ) ^ i * ((j + k + s).choose i : ℚ) * c (x + (i : ℤ)).natAbs j k = 0)
    (hunit : ∀ (p : ℕ) (hp : p.Prime) (a j k : ℕ), ¬ p ∣ a → c a j k ∈ pLocal p hp)
    (hdwork : ∀ (p : ℕ) (hp : p.Prime) (a j k : ℕ),
      c (p * a) (p * j) (p * k) - c a j k / (p : ℚ) ∈ pLocal p hp) :
    ∀ a j k, c a j k = 0 := by
  suffices h : ∀ n a j k, a + j + k = n → c a j k = 0 from fun a j k ↦ h _ a j k rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have key : ∀ a j k, a + j + k = n → j ≤ a → k ≤ a → c a j k = 0 := by
      intro a j k hn hja hka
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · exact hplane j k
      · exact eq_zero_of_evenDiff_of_dwork_of_le c s hdiff hunit hdwork ha hja hka
          fun b hb ↦ ih (b + j + k) (by omega) b j k rfl
    intro a j k hn
    by_cases h1 : j ≤ a ∧ k ≤ a
    · exact key a j k hn h1.1 h1.2
    · by_cases h2 : a ≤ j ∧ k ≤ j
      · rw [hsymm₁]
        exact key j a k (by omega) h2.1 h2.2
      · rw [hsymm₂, hsymm₁]
        exact key k a j (by omega) (by omega) (by omega)

end Ising3D
