import PCurvature.Units.GeometricArrays.ClosureProperties
import PCurvature.Units.UniversalOperator
import Mathlib.NumberTheory.Padics.RingHoms

namespace PCurvatureTheory.Diag
open scoped Nat
variable {p : ℕ} [Fact p.Prime] {X : Type} [Index X] {a b : X → ℕ}

namespace Geo

@[fun_prop] theorem pow_div_factorial (ha : Lin a) : Geo fun x => dworkPi p ^ a x / ((a x)! : ℂ_[p]) := by
  have := (geo_exp (dworkPi_pow p)).comp ha; exact this

theorem neg_one_pow (ha : Lin a) : Geo fun x => (-1 : ℂ_[p]) ^ a x :=
  ((pow_div_factorial ha).mul ((geo_moment (dworkPi_pow p)).comp ha)).congr fun x => by
    rw [div_mul_div_cancel₀ (by simp [Nat.factorial_ne_zero]), ← div_pow, div_neg_self (dworkPi_ne_zero p)]

@[fun_prop] theorem factorial_div_pow (ha : Lin a) : Geo fun x => ((a x)! : ℂ_[p]) / dworkPi p ^ a x :=
  ((neg_one_pow ha).mul ((geo_moment (dworkPi_pow p)).comp ha)).congr fun x => by
    rw [neg_pow (dworkPi p), ← mul_div_assoc, mul_div_mul_left _ _ (by simp)]

theorem choose (ha : Lin a) (hb : Lin b) : Geo fun x => ((a x).choose (b x) : ℂ_[p]) := by
  refine (ite (.le hb ha) (((factorial_div_pow ha).mul (pow_div_factorial hb)).mul ((geo_exp (dworkPi_pow p)).comp_tsub ha hb))
    (const 0)).congr fun x => ?_
  split_ifs with h
  · have := dworkPi_ne_zero p
    rw [Nat.cast_choose _ h, ← pow_mul_pow_sub _ h]; field_simp
  · simp [Nat.choose_eq_zero_of_lt (not_le.1 h)]

@[fun_prop] theorem natCast (ha : Lin a) : Geo fun x => (a x : ℂ_[p]) := by simpa using choose (p := p) ha (.const 1)

theorem descFactorial (ha : Lin a) (k : ℕ) : Geo fun x => ((a x).descFactorial k : ℂ_[p]) := by
  simpa [Nat.descFactorial_eq_factorial_mul_choose] using (const (k ! : ℂ_[p])).mul (choose ha (.const k))

end Geo

variable (p) in
def ratios : Subring ℂ_[p] where
  carrier := {c | Geo fun n : ℕ => c ^ n}
  one_mem' := by simpa using Geo.const (p := p) (X := ℕ) 1
  zero_mem' := (Geo.ite (.eq .id (.const 0)) (.const 1) (.const 0)).congr fun n => (zero_pow_eq n).symm
  mul_mem' h k := (Geo.mul h k).congr fun n => (mul_pow ..).symm
  neg_mem' h := ((Geo.neg_one_pow .id).mul h).congr fun n => (neg_pow ..).symm
  add_mem' {c d} h k := by
    change Geo _ at h k ⊢
    simp only [(Commute.all c d).add_pow', nsmul_eq_mul]
    exact .sum_antidiagonal .id ((Geo.choose Lin.id.fst Lin.id.snd.fst).mul ((h.comp Lin.id.snd.fst).mul (k.comp Lin.id.snd.snd)))

theorem mem_ratios_of_lt {c : ℂ_[p]} (h : ‖c‖ < 1) : c ∈ ratios p := by
  obtain ⟨r, h0, h1⟩ := exists_between h
  exact geo_decay (C := 1) ((norm_nonneg c).trans_lt h0) h1 fun n => by rw [norm_pow, one_mul]; gcongr

theorem padic_mem_ratios (c : ℤ_[p]) : algebraMap ℤ_[p] ℂ_[p] c ∈ ratios p := by
  obtain ⟨n, -, h⟩ := PadicInt.exists_mem_range c
  have : ‖algebraMap ℤ_[p] ℂ_[p] (c - n)‖ < 1 := by
    rw [show algebraMap ℤ_[p] ℂ_[p] (c - n) = algebraMap ℚ_[p] ℂ_[p] (c - n : ℤ_[p]) from rfl, norm_algebraMap']
    exact PadicInt.mem_nonunits.1 h
  simpa using add_mem (mem_ratios_of_lt this) (natCast_mem _ n)

theorem Geo.const_pow {c : ℂ_[p]} (hc : c ∈ ratios p) (ha : Lin a) : Geo fun x => c ^ a x := Geo.comp (f := fun n : ℕ => c ^ n) hc ha
theorem Geo.padic_pow (c : ℤ_[p]) (ha : Lin a) : Geo fun x => algebraMap ℤ_[p] ℂ_[p] c ^ a x := const_pow (padic_mem_ratios c) ha
theorem Geo.natCast_pow (c : ℕ) (ha : Lin a) : Geo fun x => (c : ℂ_[p]) ^ a x := const_pow (natCast_mem _ c) ha

attribute [fun_prop] Geo.neg_one_pow Geo.padic_pow Geo.natCast_pow Geo.choose Geo.descFactorial

end PCurvatureTheory.Diag
