import Erdos1183.SlotFiber
import Erdos1183.LinearPair

/-! A short signed residue vector gives a nonnegative representative of the
quadratic phase. No representative of a short nonzero vector can vanish. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {p : Fin m → ℕ}


def sqValue (p : Fin m → ℕ) (v : Fin m → ℤ) : ℤ :=
  ∑ i, (cofactor p i : ℤ) * v i ^ 2

def Represents (b : Choice p) (v : Fin m → ℤ) (g : ℤ) : Prop :=
  ∀ i, (v i : ZMod (p i)) = coord b i g

theorem Represents.phase (hp : ∀ i, (p i).Prime) {b : Choice p} {v : Fin m → ℤ}
    {g : ℤ} (hv : Represents b v g) :
    (sqValue p v : ZMod (radix p)) = ((phaseNum b * g^2 : ℤ) : ZMod (radix p)) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub,sqValue,phaseNum,sum_mul,← sum_sub_distrib]
  apply dvd_sum
  intro i _
  have : Fact (p i).Prime := ⟨hp i⟩
  have he : (p i : ℤ) ∣ ((mult b i).val : ℤ)^2 * g^2 - v i^2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [ZMod.natCast_zmod_val,hv i,coord,mul_pow,sub_self]
  rw [mul_assoc,← mul_sub]
  conv_lhs => rw [← cofactor_mul p i,Nat.cast_mul]
  exact mul_dvd_mul_left _ he

theorem sq_nn (p : Fin m → ℕ) (v : Fin m → ℤ) : 0 ≤ sqValue p v :=
  sum_nonneg (fun i _ => mul_nonneg (Int.natCast_nonneg _) (sq_nonneg _))

theorem Represents.nonzero (hp : ∀ i, (p i).Prime) (hi : Function.Injective p)
    {b : Choice p} {v : Fin m → ℤ} {g : ℤ} (hv : Represents b v g)
    (hg : ¬ (radix p : ℤ) ∣ g) : ∃ i, v i ≠ 0 := by
  by_contra! hn
  apply hg
  apply Int.natAbs_dvd_natAbs.mp
  rw [Int.natAbs_natCast]
  apply distinct_dvd hp hi
  intro i _
  have : Fact (p i).Prime := ⟨hp i⟩
  have he := (hv i).symm
  rw [hn,Int.cast_zero,coord] at he
  have hh := (mul_eq_zero.mp he).resolve_left (mult_ne hp hi b i)
  simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hh)

theorem sq_lower {q : ℤ} (hq : ∀ i, (p i : ℤ) ≤ q) (hq' : 0 ≤ q)
    {v : Fin m → ℤ} (hn : ∃ i, v i ≠ 0) :
    (radix p : ℤ) ≤ q * sqValue p v := by
  obtain ⟨i,hi⟩ := hn
  have hv : 1 ≤ v i^2 := by
    have := sq_pos_of_ne_zero hi
    omega
  have hs : (cofactor p i : ℤ) * v i^2 ≤ sqValue p v :=
    single_le_sum (f := fun j => (cofactor p j : ℤ)*v j^2)
      (fun _ _ => by positivity) (mem_univ _)
  have ht : (cofactor p i : ℤ) ≤ sqValue p v :=
    (le_mul_of_one_le_right (by positivity) hv).trans hs
  rw [← cofactor_mul p i,Nat.cast_mul,mul_comm]
  exact mul_le_mul (hq i) ht (by positivity) hq'

theorem sq_upper {q L : ℤ} (hq : ∀ i, q ≤ (p i : ℤ)) 
    {v : Fin m → ℤ} (hv : ∀ i, |v i| ≤ L) :
    q * sqValue p v ≤ m * L^2 * (radix p : ℤ) := by
  unfold sqValue
  rw [mul_sum]
  calc
    _ ≤ ∑ _i : Fin m, L^2 * (radix p : ℤ) := by
      apply sum_le_sum
      intro i _
      have he : v i ^ 2 ≤ L^2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hv i) 2
      rw [← cofactor_mul p i,Nat.cast_mul]
      refine (mul_le_mul_of_nonneg_right (hq i)
        (mul_nonneg (Int.natCast_nonneg _) (sq_nonneg _))).trans ?_
      calc
        _ = v i ^2 * ((cofactor p i:ℤ)*p i) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_assoc]

end
end Erdos1183.Slot
