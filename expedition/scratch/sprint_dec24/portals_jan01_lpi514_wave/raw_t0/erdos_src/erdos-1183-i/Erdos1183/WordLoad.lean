import Erdos1183.WordMoving

/-! A letter cannot have many occurrences within one window.
We may forget every slot label in the upper bound, retaining
only the ordinary digits and the actual slot ranges. -/
namespace Erdos1183.Word
open Finset
open scoped Classical
noncomputable section
open Erdos1183.Angle Erdos1183.Row Erdos1183.Slot Erdos1183.Digits

namespace Layout

variable {U : Layout} {a b c e i j k H : ℕ} {x y : ℤ}


variable {α : Type*} {s : Finset α} {X : α → ℤ}

theorem few_residue (F : α → ℤ) {P : ℕ} (hp : 0 < P) :
    Few s (fun x => F x % (P:ℤ)) P := by
  have he : (P-1)+1 = P := by omega
  refine Few.mono (few_int (k := P-1) ?_) he.le
  intro x _ y _
  have hh : (0:ℤ) < P := by exact_mod_cast hp
  have := Int.emod_lt_of_pos (F x) hh
  have := Int.emod_nonneg (F y) hh.ne'
  omega

theorem Q_close (hd : |x-y| < (U.D i:ℤ)) : |U.Q i x-U.Q i y| ≤ 1 := by
  have hh := floor_move (U.pos i) x y
  have hp : (0:ℤ) < U.D i := by exact_mod_cast U.pos i
  have h : (U.D i:ℤ) * |U.Q i x-U.Q i y| < (U.D i:ℤ)*2 := by
    exact hh.trans_lt (by omega)
  have := lt_of_mul_lt_mul_left h hp.le
  omega

theorem restore (hh : i ≤ H) (he : U.W H e x = U.W H e y)
    (ht : U.Q i x = U.Q i y) (hf : ∀ j < i, U.val j x = U.val j y) : x = y := by
  have hs := telescope (fun j hj => (w_eq.mp he).raw j (Nat.zero_le _) (lt_of_lt_of_le hj hh))
  rw [ht,sub_self,mul_zero,add_zero,sum_eq_zero] at hs
  · exact sub_eq_zero.mp hs
  · intro j hj
    rw [diff,hf _ (mem_range.mp hj),sub_self,mul_zero]

theorem load (hh : i ≤ H)
    (hd : ∀ x ∈ s, ∀ y ∈ s, |X x-X y| < (U.D i:ℤ))
    (he : Fixed s (fun x => U.W H e (X x))) :
    Few s X (2 * ∏ j ∈ range i, U.P j) := by
  have hq : Few s (fun x => U.Q i (X x)) 2 := by
    apply few_int (k := 1)
    intro x hx y hy
    exact (abs_le.mp (Q_close (hd x hx y hy))).2
  have hv := few_pi (fun j : ↥(range i) => fun x => U.val j (X x))
    (fun j => U.P j) (s := s)
    (fun j => few_residue (fun x => U.Q j (X x)) (U.ppos j))
  rw [prod_coe_sort] at hv
  refine (hq.pair hv).of_fibers ?_
  intro x hx y hy hw
  exact restore hh (he x hx y hy) (Prod.mk.inj hw).1
    (fun j hj => congrFun (Prod.mk.inj hw).2 ⟨j,mem_range.mpr hj⟩)

end Layout
end
end Erdos1183.Word
