import Erdos1183.BinMoment
import Mathlib.Data.Fintype.Pi

/-! A point count on a rectangular grid via character orthogonality. -/
namespace Erdos1183.Slot
open Finset
open scoped Classical Real
noncomputable section

variable {R : ℕ} [NeZero R]
local notation "χ" => (ZMod.stdAddChar : AddChar (ZMod R) ℂ)


theorem char_sum {α : Type*} (s : Finset α) (f : α → ZMod R) :
    χ (∑ j ∈ s, f j) = ∏ j ∈ s, χ (f j) := by
  induction s using Finset.induction_on with
  | empty => simp [AddChar.map_zero_eq_one]
  | @insert a s ha ih =>
    rw [sum_insert ha,prod_insert ha,AddChar.map_add_eq_mul,ih]

theorem orthogonal (b : ZMod R) :
    ∑ y, χ (y*b) = if b = 0 then (R:ℂ) else 0 := by
  simpa only [ZMod.card,Nat.cast_ite,Nat.cast_zero] using
    AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar R)

theorem fiber_bound {α : Type*} [Fintype α] (f : α → ZMod R) (v : ZMod R) :
    ((univ.filter (fun a => f a = v)).card : ℝ) * R ≤ ∑ y, ‖∑ a, χ (y * f a)‖ := by
  have he : ((univ.filter (fun a => f a = v)).card : ℂ) * R =
      ∑ y, (∑ a, χ (y * f a)) * χ (-(y*v)) := by
    calc
      _ = ∑ a, ∑ y, χ (y*(f a-v)) := by
        simp only [orthogonal,sub_eq_zero,← sum_filter,sum_const,nsmul_eq_mul]
      _ = _ := by
        rw [sum_comm]
        simp only [sub_eq_add_neg,mul_add,mul_neg,AddChar.map_add_eq_mul,← sum_mul]
  have hn := congrArg (fun z : ℂ => ‖z‖) he
  simp only [norm_mul,Complex.norm_natCast] at hn
  exact hn.le.trans ((norm_sum_le _ _).trans (by simp))

theorem grid_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (L : ℕ)
    (w : ι → ZMod R) (v : ZMod R) :
    ((univ.filter (fun x : ι → Fin L => (∑ i, (x i).val*w i) = v)).card : ℝ) * R ≤
    ∑ y, ∏ i, ‖binSum L (y*w i)‖ := by
  let f (x : ι → Fin L) := ∑ i, ((x i).val : ZMod R)*w i
  refine (fiber_bound f v).trans (sum_le_sum fun y _ => ?_)
  have he : ∑ x, χ (y*f x) = ∏ i, binSum L (y*w i) := by
    let g := fun i (a : Fin L) => χ ((a.val : ZMod R)*(y*w i))
    calc
      _ = ∑ x : ι → Fin L, ∏ i, g i (x i) := by
        apply sum_congr rfl
        intro x _
        unfold f
        rw [mul_sum,char_sum]
        exact prod_congr rfl fun i _ => congrArg _ (mul_left_comm y _ _)
      _ = ∏ i, ∑ a, g i a := (Fintype.prod_sum g).symm
      _ = _ := prod_congr rfl fun i _ =>
        Fin.sum_univ_eq_sum_range (fun a => χ ((a : ZMod R)*(y*w i))) L
  rw [he,norm_prod]

end
end Erdos1183.Slot
