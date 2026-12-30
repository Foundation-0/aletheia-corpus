import Mathlib

/- These are finite implications. No challenge module or conjecture is imported. -/
namespace DoorTwo
open UniqueFactorizationMonoid Finset
open scoped ComplexConjugate

/-- Integer form of the single-exponent abc input, with the constant already powered. -/
def AbcAt (m K : ℕ) : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    c ^ m ≤ K * radical (a * b * c) ^ (m+1)
/-- A single real abc bound at ε = 1/m gives the integral hypothesis exactly. -/
theorem fromRealBound {m B : ℕ} (hm : 0 < m)
    (h : ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
      (c : ℝ) ≤ B * (↑(∏ p ∈ (a*b*c).primeFactors, p) : ℝ) ^ (1 + 1 / (m : ℝ))) :
    AbcAt m (B^m) := by
  intro a b c ha hb hco e
  have r := h a b c ha hb hco e
  rw [← Nat.radical_eq_prod_primeFactors] at r
  have t := pow_le_pow_left₀ (by positivity) r m
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity),
      show (1 + 1 / (m : ℝ)) * m = ↑(m+1 : ℕ) by
        push_cast
        have : (m : ℝ) ≠ 0 := by positivity
        field_simp,
      Real.rpow_natCast] at t
  exact_mod_cast t


private theorem gapStep {a b d m K : ℕ} (abc : AbcAt m K)
    (ha : 0 < a) (hd : 0 < d) (co : a.Coprime b) (eq : a + d = b) :
    b ^ m ≤ K * radical (a * b * d) ^ (m+1) := by
  have cad : a.Coprime d := by
    rw [← Nat.coprime_add_self_right, Nat.add_comm d, eq]
    exact co
  simpa only [mul_right_comm a d b] using abc a d b ha hd cad eq

/-- The coprime Hall inequality in both directions, without real powers or asymptotic notation. -/
theorem hallGap {k K x y d : ℕ} (abc : AbcAt (k+5) K) (hx : 0 < x)
    (hy : 0 < y) (hd : 0 < d) (co : x.Coprime y)
    (gap : x^3 + d = y^2 ∨ y^2 + d = x^3) :
    (max (x^3) (y^2)) ^ k ≤ K^6 * d^(6*(k+6)) := by
  let c := max (x^3) (y^2)
  have x3 : x^3 ≤ c := le_max_left _ _
  have y2 : y^2 ≤ c := le_max_right _ _
  have hc : 0 < c := lt_of_lt_of_le (by positivity) x3
  have step : c ^ (k+5) ≤ K * radical (x^3 * y^2 * d) ^ (k+6) := by
    rcases gap with e|e
    · rw [show c = y^2 from max_eq_right (by omega)]
      exact gapStep abc (by positivity) hd (co.pow 3 2) e
    · rw [show c = x^3 from max_eq_left (by omega), mul_comm (x^3) (y^2)]
      exact gapStep abc (by positivity) hd (co.symm.pow 2 3) e
  have dvd : x^3 * y^2 * d ∣ (x*y*d)^3 := by
    refine ⟨y*d^2, ?_⟩
    ring
  have r : radical (x^3*y^2*d) ≤ x*y*d := by
    have t := radical_dvd_radical dvd (by positivity)
    rw [radical_pow _ (by decide : (3:ℕ) ≠ 0)] at t
    exact Nat.le_of_dvd (by positivity) (dvd_trans t radical_dvd_self)
  have p : (x*y*d)^6 ≤ c^5 * d^6 := by
    calc
      _ = ((x^3)^2 * (y^2)^3) * d^6 := by ring
      _ ≤ (c^2 * c^3) * d^6 := by gcongr
      _ = _ := by ring
  apply Nat.le_of_mul_le_mul_left _ (show 0 < c^(5*(k+6)) by positivity)
  change c ^ (5*(k+6)) * c^k ≤ _
  calc
    _ = (c^(k+5))^6 := by ring
    _ ≤ (K * radical (x^3*y^2*d)^(k+6))^6 := Nat.pow_le_pow_left step _
    _ = K^6 * (radical (x^3*y^2*d)^6)^(k+6) := by ring
    _ ≤ K^6 * (c^5 * d^6)^(k+6) := by
      have r6 := (Nat.pow_le_pow_left r 6).trans p
      gcongr
    _ = _ := by ring

/-- A finite pair statistic equals a double sum of squared trace amplitudes.
Rows may coincide. No simplicity or independence assumption is made. -/
theorem pairTrace {ι κ : Type} [Fintype ι] [Fintype κ] (z : ι → κ → ℂ) :
    (∑ i, ∑ j, ‖∑ a, z i a * conj (z j a)‖ ^ 2) =
      ∑ a, ∑ b, ‖∑ i, z i a * conj (z i b)‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [← Complex.normSq_eq_norm_sq, Complex.ofReal_sum, ← Complex.mul_conj,
    map_sum, map_mul, starRingEnd_self_apply, Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Congruence collisions for an arbitrary finite quotient, counting ordered
off-diagonal pairs. For a lattice reduction, each such pair gives a nonzero
difference in the kernel. -/
theorem quotientCollisions {α Q : Type} [Fintype Q] [DecidableEq Q]
    (s : Finset α) (π : α → Q) :
    s.card ^ 2 ≤ Fintype.card Q *
      (s.card + ∑ q : Q, (s.filter fun x => π x = q).card *
        ((s.filter fun x => π x = q).card - 1)) := by
  let n := fun q => (s.filter fun x => π x = q).card
  have tot : ∑ q, n q = s.card := by
    simpa [n] using Finset.sum_fiberwise s π (fun _ => (1 : ℕ))
  have ident : ∑ q, n q ^ 2 = s.card + ∑ q, n q * (n q - 1) := by
    rw [← tot, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    cases n q with
    | zero => simp
    | succ m => simp only [Nat.succ_sub_one]; ring
  have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : Q => (1 : ℕ)) n
  simpa only [one_mul, tot, one_pow, sum_const, card_univ, smul_eq_mul, mul_one, ident]
    using h

#print axioms fromRealBound
#print axioms hallGap
#print axioms pairTrace
#print axioms quotientCollisions
end DoorTwo
