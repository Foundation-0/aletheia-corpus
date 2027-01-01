import Erdos1183.Layout

/-! Telescoping a mixed-radix expansion without any boundary error.
All statements include negative physical coordinates. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Row Erdos1183.Slot Erdos1183.Digits

namespace Layout

variable {U : Layout} {a b c e i j k H : ℕ} {x y : ℤ}


theorem parts (U : Layout) (i : ℕ) (x : ℤ) :
    U.Q i x = U.val i x + (U.P i:ℤ)*(U.raw i x + (U.R i:ℤ)*U.Q (i+1) x) := by
  have hx : U.Q (i+1) x = U.Q i x/(U.P i:ℤ)/(U.R i:ℤ) := by
    unfold Q
    rw [U.next,Nat.cast_mul,Nat.cast_mul,
      ← Int.ediv_ediv_of_nonneg (mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)),
      ← Int.ediv_ediv_of_nonneg (Int.natCast_nonneg _)]
    rfl
  rw [hx,U.raw_eq,Int.emod_add_mul_ediv]
  exact (Int.emod_add_mul_ediv _ _).symm

def diff (U : Layout) (x y : ℤ) (i : ℕ) :=
  (U.D i:ℤ)*(U.val i x-U.val i y)

theorem step_diff (hi : U.raw i x = U.raw i y) :
    (U.D i:ℤ)*(U.Q i x-U.Q i y) = U.diff x y i +
      (U.D (i+1):ℤ)*(U.Q (i+1) x-U.Q (i+1) y) := by
  have hd : (U.D (i+1):ℤ) = (U.D i:ℤ) * U.P i * U.R i := by exact_mod_cast U.next i
  rw [U.parts i x,U.parts i y,hi,hd,diff]
  ring

theorem telescope (h : ∀ i < H, U.raw i x = U.raw i y) :
    x-y = (∑ i ∈ range H, U.diff x y i) + (U.D H:ℤ)*(U.Q H x-U.Q H y) := by
  induction H with
  | zero => simp [Q,U.first]
  | succ n ih =>
    have hh := ih (fun i hi => h i (by omega))
    rw [sum_range_succ,add_assoc,← step_diff (h n (by omega))]
    exact hh

end Layout
end
end Erdos1183.Word
