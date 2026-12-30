import Mathlib.Algebra.Polynomial.HasseDeriv
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand

noncomputable section
namespace PCurvatureTheory.Zero.Antecedent
open PowerSeries Finset
variable {R R' : Type*} [CommRing R] [CommRing R'] {p : ℕ}

def hasse (k : ℕ) : R⟦X⟧ →+ R⟦X⟧ :=
  .mk' (fun y => PowerSeries.mk fun n => (n + k).choose k * coeff (n + k) y) fun y z => by ext; simp [mul_add]

@[simp] theorem coeff_hasse (k n : ℕ) (y : R⟦X⟧) : coeff n (hasse k y) = (n + k).choose k * coeff (n + k) y := by simp [hasse]

theorem hasse_coe (k : ℕ) (f : Polynomial R) : hasse k (f : R⟦X⟧) = f.hasseDeriv k := by
  ext; simp [Polynomial.hasseDeriv_coeff]

theorem map_hasse (f : R →+* R') (k : ℕ) (y : R⟦X⟧) : PowerSeries.map f (hasse k y) = hasse k (PowerSeries.map f y) := by ext; simp

theorem factorial_smul_hasse (k : ℕ) (y : R⟦X⟧) : k.factorial • hasse k y = (derivative (R := R))^[k] y := by
  ext n
  rw [map_nsmul, coeff_iterate_derivative, Nat.ascFactorial_eq_factorial_mul_choose]
  simp [mul_assoc]

theorem hasse_mul (k : ℕ) (f g : R⟦X⟧) : hasse k (f * g) = ∑ ij ∈ antidiagonal k, hasse ij.1 f * hasse ij.2 g := by
  ext n
  have h := congrArg (·.coeff n) (Polynomial.hasseDeriv_mul k (trunc (n + k + 1) f) (trunc (n + k + 1) g))
  simp only [Polynomial.hasseDeriv_coeff, Polynomial.finsetSum_coeff, Polynomial.coeff_mul, coeff_trunc] at h
  simp only [coeff_hasse, map_sum, coeff_mul]
  refine Eq.trans (congrArg _ (sum_congr rfl fun x hx => ?_)) (h.trans (sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_))
  · rw [mem_antidiagonal] at hx
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]
  · rw [mem_antidiagonal] at hx hy
    rw [ite_eq_left (by omega), ite_eq_left (by omega)]

theorem dvd_hasse {M M' k : ℕ} {y : R⟦X⟧} (h : X ^ M' ∣ y) (le : M + k ≤ M') : X ^ M ∣ hasse k y := by
  rw [X_pow_dvd_iff] at h ⊢
  intro n hn
  simp [h (n + k) (by omega)]

def psi (p : ℕ) : R⟦X⟧ →+ R⟦X⟧ := .mk' (fun y => PowerSeries.mk fun n => coeff (p * n) y) fun y z => by ext; simp

@[simp] theorem coeff_psi (n : ℕ) (y : R⟦X⟧) : coeff n (psi p y) = coeff (p * n) y := by simp [psi]

theorem psi_coe (hp : p ≠ 0) (f : Polynomial R) : psi p (f : R⟦X⟧) = f.contract p := by
  ext; simp [Polynomial.coeff_contract hp, mul_comm]

theorem psi_mul_expand (hp : p ≠ 0) (f y : R⟦X⟧) : psi p (f * expand p hp y) = psi p f * y := by
  ext n
  simp only [coeff_psi, coeff_mul]
  refine (sum_of_injOn (fun x => (p * x.1, p * x.2)) ?_ ?_ ?_ fun x _ => by simp only [coeff_expand_mul]).symm
  · intro x _ y _ h
    simpa [hp, Prod.ext_iff] using h
  · intro x hx
    simp_all [← mul_add]
  · rintro ⟨i, j⟩ h hn
    rw [coeff_expand_of_not_dvd, mul_zero]
    rw [mem_antidiagonal] at h
    rintro ⟨j, rfl : _ = p * j⟩
    obtain ⟨i, rfl⟩ : p ∣ i := (Nat.dvd_add_left (dvd_mul_right p j)).1 ⟨n, h⟩
    exact hn ⟨(i, j), by simpa [← mul_add, hp] using h, rfl⟩

theorem coeff_shift_expand (hp : p ≠ 0) (i j : Fin p) (n : ℕ) (y : R⟦X⟧) :
    coeff (p * n + i) (X ^ (j : ℕ) * expand p hp y) = if i = j then coeff n y else 0 := by
  split_ifs with h
  · rw [h, coeff_X_pow_mul, coeff_expand_mul]
  · rw [coeff_X_pow_mul', ite_eq_right_iff]
    refine fun le => coeff_expand_of_not_dvd _ _ _ fun ⟨m, hm⟩ => h (Fin.ext ?_)
    simpa [Nat.mod_eq_of_lt] using congrArg (· % p) (show p * n + i = p * m + j by omega)

variable [Fact p.Prime] [CharP R p] (hp : p ≠ 0)

theorem hasse_expand (y : R⟦X⟧) : hasse p (expand p hp y) = expand p hp (derivative y) := by
  ext n
  by_cases h : p ∣ n
  · obtain ⟨n, rfl⟩ := h
    have := CharP.natCast_eq_natCast' R p (Choose.choose_mul_mul_modEq_choose_nat (p := p) (a := n + 1) (b := 1))
    rw [mul_one] at this
    rw [coeff_hasse, ← Nat.mul_succ, this, coeff_expand_mul, coeff_expand_mul, coeff_derivative]
    simp [mul_comm]
  · simp [coeff_expand, h]

theorem expand_psi (y : R⟦X⟧) : expand p hp (psi p y) = ∑ i ∈ range p, (-X) ^ i * hasse i y := by
  ext n
  have h (i) (hi : i ∈ range p) : coeff n ((-X) ^ i * hasse i y) = (((-1) ^ i * (n % p).choose i : ℤ) : R) * coeff n y := by
    have := CharP.natCast_eq_natCast' R p (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := i))
    rw [Nat.mod_eq_of_lt (mem_range.1 hi), Nat.div_eq_of_lt (mem_range.1 hi), Nat.choose_zero_right, mul_one] at this
    rw [show (-X : R⟦X⟧) ^ i = C ((-1) ^ i) * X ^ i by simp [← mul_pow], mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    push_cast [← this]
    split_ifs with le
    · simp [le, mul_assoc]
    · simp [Nat.choose_eq_zero_of_lt (not_le.1 le)]
  rw [map_sum, sum_congr rfl h, ← sum_mul, ← Int.cast_sum,
    ← sum_subset (range_subset_range.2 (Nat.mod_lt n hp.bot_lt : n % p + 1 ≤ p)) fun i _ hi => by
      simp [Nat.choose_eq_zero_of_lt (show n % p < i by simpa using hi)],
    Int.alternating_sum_range_choose, coeff_expand]
  by_cases h : p ∣ n <;> simp [h, ← Nat.dvd_iff_mod_eq_zero, Nat.mul_div_cancel']

end PCurvatureTheory.Zero.Antecedent
