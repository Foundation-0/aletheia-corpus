import Erdos1183.SlotChoice

/-! Pack the rotated residue vector as an unreduced nonnegative sum.
Its quotient by the radix has few possible values. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {p : Fin m → ℕ}


def digit (b : Choice p) (n : ℕ) (i : Fin m) : ℕ :=
  (mult b i * (n : ZMod (p i))).val

def packed (b : Choice p) (n : ℕ) : ℕ :=
  ∑ i, ((b i).val + 1) * cofactor p i * digit b n i

theorem radix_pos (hp : ∀ i, (p i).Prime) : 0 < radix p :=
  prod_pos fun i _ => (hp i).pos

theorem digit_small (hp : ∀ i, (p i).Prime) (b : Choice p) (n : ℕ) (i : Fin m) :
    digit b n i < p i := by
  have : Fact (p i).Prime := ⟨hp i⟩
  exact ZMod.val_lt _

theorem packed_one (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (b : Choice p) (n : ℕ) (i : Fin m) : (packed b n : ZMod (p i)) = n := by
  have : Fact (p i).Prime := ⟨hp i⟩
  unfold packed
  rw [Nat.cast_sum,sum_eq_single i]
  · rw [Nat.cast_mul,Nat.cast_mul,digit,ZMod.natCast_zmod_val,← mul_assoc,
      mult_spec hp hi,one_mul]
  · intro j _ hj
    rw [Nat.cast_mul,Nat.cast_mul,
      (ZMod.natCast_eq_zero_iff _ _).mpr (cofactor_dvd p hj.symm),mul_zero,zero_mul]
  · simp

theorem radix_congr (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    {a b : ℕ} (h : ∀ i, (a : ZMod (p i)) = b) :
    a % radix p = b % radix p := by
  rw [← ZMod.natCast_eq_natCast_iff']
  have he : ((a:ℤ) : ZMod (radix p)) = ((b:ℤ) : ZMod (radix p)) := by
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub,← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
    apply distinct_dvd hp hi
    intro i _
    have hc : ((a:ℤ) : ZMod (p i)) = ((b:ℤ) : ZMod (p i)) := by simpa using h i
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at hc
    simpa using Int.natAbs_dvd_natAbs.mpr hc
  simpa using he

theorem packed_mod (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    (b : Choice p) {n : ℕ} (hn : n < radix p) :
    packed b n % radix p = n :=
  (radix_congr hp hi (packed_one hp hi b n)).trans (Nat.mod_eq_of_lt hn)

theorem packed_quotient (hp : ∀ i, (p i).Prime) (b : Choice p) (n : ℕ) :
    packed b n / radix p < (∑ i, p i) + 1 := by
  rw [Nat.div_lt_iff_lt_mul (radix_pos hp),add_mul,one_mul]
  apply lt_of_le_of_lt _ (Nat.lt_add_of_pos_right (radix_pos hp))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  calc
    _ ≤ p i * cofactor p i * p i := Nat.mul_le_mul
      (Nat.mul_le_mul_right _ (digit_lt b i).le) (digit_small hp b n i).le
    _ = _ := by rw [mul_assoc,cofactor_mul]

theorem cofactor_fast {R : ℕ} (hu : ∀ i, (p i).Coprime R) (i : Fin m) :
    (cofactor p i : ZMod R) = (radix p : ZMod R) * (p i : ZMod R)⁻¹ := by
  rw [← cofactor_mul p i,Nat.cast_mul,mul_assoc,ZMod.coe_mul_inv_eq_one _ (hu i),mul_one]

theorem packed_fast {R : ℕ} (hu : ∀ i, (p i).Coprime R) (b : Choice p) (n : ℕ) :
    (packed b n : ZMod R) =
      (radix p : ZMod R) * ∑ i, (digit b n i : ZMod R) * coefficient R p b i := by
  rw [packed,Nat.cast_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  unfold coefficient
  push_cast
  rw [cofactor_fast hu]
  ring

end
end Erdos1183.Slot
