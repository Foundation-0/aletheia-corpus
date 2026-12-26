import Mathlib

/-!
# Erdős #700(c) — Round 1 (Model A) skeleton

Notation: `f n = min_{1<k≤n/2} gcd(n, C(n,k))` (verbatim from FormalConjectures `Erdos700.f`).
The *saving* at index `k` is `n / gcd(n, C(n,k))`; thus `n / f n` is the largest saving.

Proven here (no `sorry`):
* `div_gcd_dvd_choose`      : `n / gcd(n,k) ∣ C(n,k)`                       (0 < k)
* `div_gcd_dvd_gcd_choose`  : `n / gcd(n,k) ∣ gcd(n, C(n,k))`
* `saving_le_gcd`           : `n / gcd(n, C(n,k)) ≤ gcd(n,k)`                (0 < k ≤ n)
  i.e. any index `k` saves at most `gcd(n,k)`: a saving `≥ (log n)^A` forces `gcd(n,k) ≥ (log n)^A`.
* `saving_of_lucas_pair`    : if primes `p ≠ q` divide `n` exactly once and neither divides `C(n,k)`,
  then the saving at `k` is at least `p*q`.

Stated, open (`sorry`): `BoxPair` (Round-1 bottleneck) and Erdős #700(c).
-/

namespace PP1

/-- `n / gcd(n,k)` divides `C(n,k)`, from `k * C(n,k) = n * C(n-1,k-1)`. -/
theorem div_gcd_dvd_choose (n k : ℕ) (hk : 0 < k) :
    n / Nat.gcd n k ∣ n.choose k := by
  have hg : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_right n hk
  have hdiv : n ∣ n.choose k * k := by
    rcases n with _ | m
    · exact ⟨0, by simp [Nat.choose_eq_zero_of_lt hk]⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact ⟨m.choose j, by rw [Nat.add_one_mul_choose_eq]⟩
  have hcop : Nat.Coprime (n / Nat.gcd n k) (k / Nat.gcd n k) :=
    Nat.coprime_div_gcd_div_gcd hg
  have h2 : n / Nat.gcd n k ∣ n.choose k * (k / Nat.gcd n k) := by
    obtain ⟨c, hc⟩ := hdiv
    refine ⟨c, Nat.eq_of_mul_eq_mul_right hg ?_⟩
    calc n.choose k * (k / Nat.gcd n k) * Nat.gcd n k
        = n.choose k * (k / Nat.gcd n k * Nat.gcd n k) := by rw [Nat.mul_assoc]
      _ = n.choose k * k := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_right n k)]
      _ = n * c := hc
      _ = (n / Nat.gcd n k * Nat.gcd n k) * c := by
            rw [Nat.div_mul_cancel (Nat.gcd_dvd_left n k)]
      _ = n / Nat.gcd n k * c * Nat.gcd n k := by ring
  exact hcop.dvd_of_dvd_mul_right h2

theorem div_gcd_dvd_gcd_choose (n k : ℕ) (hk : 0 < k) :
    n / Nat.gcd n k ∣ Nat.gcd n (n.choose k) :=
  Nat.dvd_gcd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n k)) (div_gcd_dvd_choose n k hk)

/-- The saving at `k` is at most `gcd(n,k)`. -/
theorem saving_le_gcd (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    n / Nat.gcd n (n.choose k) ≤ Nat.gcd n k := by
  have hn : 0 < n := lt_of_lt_of_le hk hkn
  have hG : 0 < Nat.gcd n (n.choose k) := Nat.gcd_pos_of_pos_left _ hn
  have hd : 0 < Nat.gcd n k := Nat.gcd_pos_of_pos_right n hk
  have h1 : n / Nat.gcd n k ≤ Nat.gcd n (n.choose k) :=
    Nat.le_of_dvd hG (div_gcd_dvd_gcd_choose n k hk)
  -- n = gcd(n,k) * (n / gcd(n,k)) ≤ gcd(n,k) * gcd(n, C)
  have h2 : n ≤ Nat.gcd n k * Nat.gcd n (n.choose k) := by
    calc n = Nat.gcd n k * (n / Nat.gcd n k) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left n k)).symm
      _ ≤ Nat.gcd n k * Nat.gcd n (n.choose k) := Nat.mul_le_mul_left _ h1
  exact (Nat.div_le_iff_le_mul_add_pred hG).2 (by nlinarith)

/-- Two "Lucas-absent" primes give saving ≥ pq (squarefree-at-p,q version). -/
theorem saving_of_lucas_pair (n k p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (_hn : 0 < n) (hpn : p ∣ n) (hqn : q ∣ n)
    (hpC : ¬ p ∣ n.choose k) (hqC : ¬ q ∣ n.choose k) :
    p * q ∣ n / Nat.gcd n (n.choose k) := by
  set g := Nat.gcd n (n.choose k)
  have hgdvd : g ∣ n := Nat.gcd_dvd_left _ _
  have hpg : Nat.Coprime p g := (Nat.Prime.coprime_iff_not_dvd hp).2
    (fun h => hpC (h.trans (Nat.gcd_dvd_right _ _)))
  have hqg : Nat.Coprime q g := (Nat.Prime.coprime_iff_not_dvd hq).2
    (fun h => hqC (h.trans (Nat.gcd_dvd_right _ _)))
  have hpqn : p * q ∣ n :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).2 hpq) hpn hqn
  have hcop : Nat.Coprime (p * q) g := Nat.Coprime.mul_left hpg hqg
  -- n = g * (n/g) and gcd(pq, g) = 1  ⇒  pq ∣ n/g
  have : p * q ∣ g * (n / g) := by rwa [Nat.mul_div_cancel' hgdvd]
  exact hcop.dvd_of_dvd_mul_left this

/-! ## Statements left open -/

/-- `k ≼_p n` : every base-`p` digit of `k` is at most the corresponding digit of `n`
(by Lucas, equivalent to `¬ p ∣ C(n,k)` for prime `p`). -/
def DigitLe (p k n : ℕ) : Prop := ∀ i, (k / p ^ i) % p ≤ (n / p ^ i) % p

/-- **Round-1 bottleneck (BoxPair, fixed `s`).** For every `s` there are `C, x₀` such that every
`n ≥ x₀` with `Q(n) ≤ (log n)^s` has `s` distinct primes `p₁,…,p_s ∥ n`, each `> (log n)^{1/2}`,
and an interior `0 < k < n` with `k ≼_{pᵢ} n` for all `i`.  (Stated with an abstract
bound `L n ≈ log n` to stay in `ℕ`.) -/
def BoxPair (s : ℕ) (L : ℕ → ℕ) : Prop :=
  ∃ x₀, ∀ n ≥ x₀, (∀ p a, p.Prime → p ^ a ∣ n → p ^ a ≤ L n ^ s) →
    ∃ S : Finset ℕ, S.card = s ∧ (∀ p ∈ S, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n ∧ L n < p ^ 2) ∧
      ∃ k, 0 < k ∧ k < n ∧ ∀ p ∈ S, DigitLe p k n

end PP1

#print axioms PP1.div_gcd_dvd_choose
#print axioms PP1.saving_le_gcd
#print axioms PP1.saving_of_lucas_pair
