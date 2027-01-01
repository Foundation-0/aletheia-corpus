import Erdos1183.Regular

/-! The two large-gap conclusions for a single collision can be
multiplied before any sum over starts. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical
noncomputable section
variable {m : ℕ} {p : Fin m → ℕ}

open Erdos1183.Row

variable {a M L w R z : ℕ} [NeZero R] {banned : Finset ℕ}


theorem product_gap {P K : ℕ} (hk : 0 < K) (hv : 2*K^2 ≤ P)
    {g d : ℤ} (hg : P/K < g.natAbs) (hd : P/K < d.natAbs) :
    2*(P:ℤ) ≤ |g| * |d| := by
  have hh := (Nat.div_lt_iff_lt_mul hk).mp hg
  have hh' := (Nat.div_lt_iff_lt_mul hk).mp hd
  have ht : 2*P ≤ g.natAbs*d.natAbs := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < K^2 by positivity)
    calc
      _ = P*(2*K^2) := by ring
      _ ≤ P*P := Nat.mul_le_mul_left P hv
      _ ≤ g.natAbs*K*(d.natAbs*K) := Nat.mul_le_mul hh.le hh'.le
      _ = _ := by ring
  rw [← Int.natCast_natAbs,← Int.natCast_natAbs]
  exact_mod_cast ht

theorem gap_room {q : ℕ} (hq : 2 ≤ q) (hm : 6 ≤ m) (hw : (4*w)^4 ≤ q)
    (hl : ∀ i, q ≤ p i) : 2*(q*(4*w)^m)^2 ≤ radix p := by
  apply le_trans _ (radix_min hl)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = 2^2*q^4*((4*w)^4)^m := by
      rw [← pow_mul (4*w) 4 m,mul_comm 4 m,pow_mul]
      ring
    _ ≤ q^2*q^4*q^m := by gcongr
    _ = q^6*q^m := by ring
    _ ≤ q^m*q^m := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hm)
    _ = _ := by ring

theorem short_of_main {x y B C : ℤ} {b : Choice p} (hp : ∀ i, (p i).Prime)
    (hl : 0 < L) (hw : L ≤ w) (he : main b L B C x = main b L B C y) :
    Short b w (x-y) := by
  intro i
  have hv := abs_le.mp (smallVector_bound (by omega) he i)
  exact ⟨⟨smallVector b x y i,mem_Icc.mpr (by omega)⟩,
    (smallVector_rep hp b x y i).symm⟩

end
end Erdos1183.Slot
