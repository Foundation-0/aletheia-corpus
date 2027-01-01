import Erdos1183.ShortWitness

/-! Rotated digit coordinates and the integer numerator of the quadratic phase. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {p : Fin m → ℕ}


def mult (b : Choice p) (i : Fin m) : ZMod (p i) :=
  (↑(((b i).val + 1) * cofactor p i))⁻¹

def coord (b : Choice p) (i : Fin m) (g : ℤ) : ZMod (p i) := mult b i * g

def phaseNum (b : Choice p) : ℤ :=
  ∑ i, (cofactor p i : ℤ) * ((mult b i).val : ℤ)^2

theorem p_dvd_radix (p : Fin m → ℕ) (i : Fin m) : p i ∣ radix p :=
  dvd_prod_of_mem _ (mem_univ _)

theorem mod_lower {x y : ℤ} (he : (x : ZMod (radix p)) = y) (i : Fin m) :
    (x : ZMod (p i)) = y := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at he ⊢
  exact dvd_trans (Int.natCast_dvd_natCast.mpr (p_dvd_radix p i)) he

theorem cofactor_ne (hp : ∀ i, (p i).Prime) (hi : Function.Injective p) (i : Fin m) :
    (cofactor p i : ZMod (p i)) ≠ 0 := by
  rw [Ne,ZMod.natCast_eq_zero_iff]
  exact (hp i).coprime_iff_not_dvd.mp (cofactor_coprime hp hi i).symm

theorem digit_lt (b : Choice p) (i : Fin m) : (b i).val + 1 < p i := by
  have := (b i).isLt
  omega

theorem mult_spec (hp : ∀ i, (p i).Prime) (hi : Function.Injective p) (b : Choice p)
    (i : Fin m) : ((↑((b i).val+1) : ZMod (p i)) * cofactor p i) * mult b i = 1 := by
  have h : ((b i).val+1).Coprime (p i) := by
    apply Nat.Coprime.symm
    exact (hp i).coprime_iff_not_dvd.mpr (fun he =>
      (Nat.not_le.mpr (digit_lt b i)) (Nat.le_of_dvd (Nat.succ_pos _) he))
  rw [← Nat.cast_mul]
  exact ZMod.coe_mul_inv_eq_one _ (h.mul_left (cofactor_coprime hp hi i))

theorem mult_ne (hp : ∀ i, (p i).Prime) (hi : Function.Injective p) (b : Choice p)
    (i : Fin m) : mult b i ≠ 0 := by
  have : Fact (p i).Prime := ⟨hp i⟩
  intro h
  have he := mult_spec hp hi b i
  rw [h,mul_zero] at he
  exact zero_ne_one he

theorem mult_inj (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (b c : Choice p) (i : Fin m) (h : mult b i = mult c i) : b i = c i := by
  have : Fact (p i).Prime := ⟨hp i⟩
  have he := mult_spec hp hi b i
  rw [h] at he
  have h1 := mul_right_cancel₀ (mult_ne hp hi c i) (he.trans (mult_spec hp hi c i).symm)
  have h2 := congrArg ZMod.val (mul_right_cancel₀ (cofactor_ne hp hi i) h1)
  rw [ZMod.val_natCast_of_lt (digit_lt b i),ZMod.val_natCast_of_lt (digit_lt c i)] at h2
  exact Fin.ext (Nat.succ.inj h2)

theorem phase_eval (hp : ∀ i, (p i).Prime) (b : Choice p) (i : Fin m) :
    (phaseNum b : ZMod (p i)) = (cofactor p i : ZMod (p i)) * mult b i ^2 := by
  have : Fact (p i).Prime := ⟨hp i⟩
  unfold phaseNum
  rw [Int.cast_sum,sum_eq_single i]
  · push_cast
    rw [ZMod.natCast_zmod_val]
  · intro j _ hj
    rw [Int.cast_mul,Int.cast_natCast,
      (ZMod.natCast_eq_zero_iff _ _).mpr (cofactor_dvd p hj.symm),zero_mul]
  · simp

end
end Erdos1183.Slot
