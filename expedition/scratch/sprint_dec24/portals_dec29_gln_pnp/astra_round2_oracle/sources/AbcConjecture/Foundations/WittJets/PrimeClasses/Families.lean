module

public import AbcConjecture.Foundations.Statement.RingIdentity

@[expose] public section

open UniqueFactorizationMonoid

namespace AbcFoundations.WittJets.PrimeClasses
variable {r m : ℕ}

def cls (r v : ℕ) : Fin (r ^ 2 + 1) := if h : v ≤ r ^ 2 then ⟨v, Nat.lt_succ_of_le h⟩ else 0
def root (r v : ℕ) : ℕ := if v ≤ r ^ 2 then 1 else v / r
def ex (r : ℕ) (j : Fin (r ^ 2 + 1)) : ℕ := if j = 0 then r else j
def part (r m : ℕ) (j : Fin (r ^ 2 + 1)) : ℕ :=
  ∏ l ∈ m.primeFactors with cls r (m.factorization l) = j, l ^ root r (m.factorization l)

theorem ex_mem (hr : 1 ≤ r) (j : Fin (r ^ 2 + 1)) : 1 ≤ ex r j ∧ ex r j ≤ r ^ 2 := by
  unfold ex
  split_ifs with h
  · exact ⟨hr, Nat.le_self_pow two_ne_zero r⟩
  · exact ⟨Nat.pos_of_ne_zero fun e => h (Fin.ext e), Nat.le_of_lt_succ j.2⟩

private theorem ex_cls_of_le {v : ℕ} (hv : 0 < v) (h : v ≤ r ^ 2) : ex r (cls r v) = v ∧ root r v = 1 := by
  have : (⟨v, Nat.lt_succ_of_le h⟩ : Fin (r ^ 2 + 1)) ≠ 0 := fun e => hv.ne' (congrArg Fin.val e)
  simp only [ex, cls, root, h, ↓reduceDIte, ↓reduceIte, this, and_self]

private theorem ex_cls_of_lt {v : ℕ} (h : r ^ 2 < v) : ex r (cls r v) = r ∧ root r v = v / r := by
  simp only [ex, cls, root, h.not_ge, ↓reduceDIte, ↓reduceIte, and_self]

private theorem ex_mul_root_le {v : ℕ} (hv : 0 < v) : ex r (cls r v) * root r v ≤ v := by
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(ex_cls_of_le hv h).2, (ex_cls_of_le hv h).1, mul_one]
  · rw [(ex_cls_of_lt h).2, (ex_cls_of_lt h).1]
    exact Nat.mul_div_le v r

private theorem le_pred_ex_mul_root (hr : 1 ≤ r) {v : ℕ} (hv : 0 < v) :
    (v : ℝ) - 1 - 2 / r * v ≤ ((ex r (cls r v) : ℝ) - 1) * root r v := by
  have hr' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  rcases le_or_gt v (r ^ 2) with h | h
  · rw [(ex_cls_of_le hv h).2, (ex_cls_of_le hv h).1, Nat.cast_one, mul_one]
    exact sub_le_self _ (by positivity)
  · rw [(ex_cls_of_lt h).2, (ex_cls_of_lt h).1]
    have h₁ : (v : ℝ) ≤ r * (v / r : ℕ) + r := by exact_mod_cast (Nat.lt_mul_div_succ v hr).le
    have h₂ : ((v / r : ℕ) : ℝ) ≤ v / r := Nat.cast_div_le
    have h₃ : (r : ℝ) ≤ v / r := by
      rw [le_div_iff₀ hr', ← sq]
      exact_mod_cast h.le
    have h₄ : 2 / (r : ℝ) * v = 2 * (v / r) := by ring
    linarith

theorem part_pos (j : Fin (r ^ 2 + 1)) : 0 < part r m j :=
  Finset.prod_pos fun _ hl => pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hl).1) _

private theorem order_pos {l : ℕ} (hl : l ∈ m.primeFactors) : 0 < m.factorization l :=
  Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hl)

theorem part_pow_dvd (hm : m ≠ 0) (j : Fin (r ^ 2 + 1)) : part r m j ^ ex r j ∣ m := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hm]
  rw [part, ← Finset.prod_pow]
  refine dvd_trans (Finset.prod_dvd_prod_of_dvd _ (fun l => l ^ m.factorization l) fun l hl => ?_)
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _))
  obtain ⟨hl', e⟩ := Finset.mem_filter.1 hl
  rw [← pow_mul, mul_comm, ← e]
  exact pow_dvd_pow _ (ex_mul_root_le (order_pos hl'))

theorem part_dvd (hr : 1 ≤ r) (hm : m ≠ 0) (j : Fin (r ^ 2 + 1)) : part r m j ∣ m :=
  (dvd_pow_self _ (Nat.ne_of_gt (ex_mem hr j).1)).trans (part_pow_dvd hm j)

theorem part_coprime {j j' : Fin (r ^ 2 + 1)} (h : j ≠ j') : Nat.Coprime (part r m j) (part r m j') := by
  refine Nat.Coprime.prod_left fun l hl => Nat.Coprime.prod_right fun l' hl' => ?_
  obtain ⟨hl, e⟩ := Finset.mem_filter.1 hl
  obtain ⟨hl', e'⟩ := Finset.mem_filter.1 hl'
  refine Nat.coprime_pow_primes _ _ (Nat.prime_of_mem_primeFactors hl) (Nat.prime_of_mem_primeFactors hl') ?_
  rintro rfl
  exact h (e.symm.trans e')

private theorem sum_mul_log_part (g : Fin (r ^ 2 + 1) → ℝ) : ∑ j, Real.log (part r m j) * g j =
    ∑ l ∈ m.primeFactors, g (cls r (m.factorization l)) * root r (m.factorization l) * Real.log l := by
  rw [← Finset.sum_fiberwise m.primeFactors fun l => cls r (m.factorization l)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [part, Nat.cast_prod, Real.log_prod fun l hl => ?_, Finset.sum_mul]
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [(Finset.mem_filter.1 hl).2, Nat.cast_pow, Real.log_pow]
    ring
  · exact Nat.cast_ne_zero.2 (pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hl).1) _).ne'

private theorem log_eq_sum (m : ℕ) : Real.log m = ∑ l ∈ m.primeFactors, m.factorization l * Real.log l :=
  Real.log_nat_eq_sum_factorization m

private theorem log_radical (m : ℕ) : Real.log (radical m : ℕ) = ∑ l ∈ m.primeFactors, Real.log l := by
  rw [Nat.radical_eq_prod_primeFactors, Nat.cast_prod,
    Real.log_prod fun l hl => Nat.cast_ne_zero.2 (Nat.pos_of_mem_primeFactors hl).ne']

theorem sum_ex_le : ∑ j, Real.log (part r m j) * ex r j ≤ Real.log m := by
  rw [sum_mul_log_part, log_eq_sum]
  refine Finset.sum_le_sum fun l hl => mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg l)
  exact_mod_cast ex_mul_root_le (order_pos hl)

theorem le_sum_pred_ex (hr : 1 ≤ r) : Real.log m - Real.log (radical m : ℕ) - 2 / r * Real.log m ≤
    ∑ j, Real.log (part r m j) * ((ex r j : ℝ) - 1) := by
  rw [sum_mul_log_part, log_radical, log_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun l hl => ?_
  have := mul_le_mul_of_nonneg_right (le_pred_ex_mul_root hr (order_pos hl)) (Real.log_natCast_nonneg l)
  linarith

theorem log_radical_mul {m n : ℕ} (h : Nat.Coprime m n) :
    Real.log (radical (m * n) : ℕ) = Real.log (radical m : ℕ) + Real.log (radical n : ℕ) := by
  rw [radical_mul (Nat.coprime_iff_isRelPrime.1 h), Nat.cast_mul,
    Real.log_mul (Nat.cast_pos.2 (Nat.radical_pos m)).ne' (Nat.cast_pos.2 (Nat.radical_pos n)).ne']

end AbcFoundations.WittJets.PrimeClasses
