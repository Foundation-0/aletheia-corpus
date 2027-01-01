import Erdos1183.TerminalConicPhase

/-! A failed separation yields a small scalar multiple of a pure
square at every angular slot. -/

namespace Erdos1183.Terminal.Conic
open Finset Angle Row Slot
open scoped Classical

variable {γ ι : Type*} [Fintype ι] {s N P : ℕ} {M B : ℤ} {key : ℤ → γ}
variable {G : Sheet} {p : Point} {a b e : Line}

theorem short_sum {α : Type*} {f : α → ℤ} {S : Finset α}
    (h : ∀ i ∈ S, ShortMod P B (f i)) :
    ShortMod P (S.card*B) (∑ i ∈ S, f i) := by
  induction S using Finset.induction with
  | empty => simp only [card_empty,Nat.cast_zero,zero_mul,sum_empty]; exact ShortMod.direct _ (by simp)
  | @insert a S ha ih =>
    rw [card_insert_of_notMem ha,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm,
      sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem Certificate.small {ok : Line → Prop} {q : Vec}
    (T : Certificate ok row (square p) (N^2)) (H : Broad s N M)
    (hb : 0 ≤ B) (he : ∀ e, ok e → ShortMod P ((N:ℤ)^9*B) (q ⬝ᵥ row e)) :
    ShortMod P (M*B) (T.d*(q ⬝ᵥ square p)) := by
  have h := congrArg (q ⬝ᵥ ·) T.apply
  simp only [dotProduct_sum,dotProduct_smul] at h
  simp only [zsmul_eq_mul,Int.cast_id] at h
  rw [← h]
  refine (short_sum (B := (N:ℤ)^11*((N:ℤ)^9*B)) (fun i _ =>
    (he _ (T.valid i)).mul (H.scaled (T.price i)))).mono ?_
  simpa using H.bill hb

theorem Sheet.square_phase (H : Broad s N M) (U : Frame ι M key) (i : ι)
    (ha : G.Match s key a) (hb : G.Match s key b)
    (T : Certificate (G.Match s key) row (square p) (N^2)) :
    let C := U.data i
    ShortMod (radix C.p) (M*C.B)
      (T.d * (phaseNum C.b * (dot (G.model C.D a b).slope p)^2)) := by
  have hh := T.small H (U.data i).control.bpos.le (fun _ he => lift_edge H U i ha hb he)
  rwa [leading,form_coeff,quad_pure] at hh

end Erdos1183.Terminal.Conic
