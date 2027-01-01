import Erdos1183.TreeMeter

/-! The active angular fee vanishes both above its crossing and
whenever the entire root falls short of the threshold. -/

namespace Erdos1183.Tree.Sweep.Meter
open Finset Segment Terminal.Giant
open scoped Classical BigOperators
noncomputable section

variable {α : Type*} [PartialOrder α] [DecidableEq α] [Fintype α]
    {P Q : Node α} {wt : α → ℕ} {x y : ℕ}
    {X : Finset α} {M : ℤ} {V : Erdos1183.Angle.Channel M}
    (D : Meter V)

theorem outside (h : Match V D.J (Threshold.cutoff V) x y) :
    x+Threshold.cutoff V < y := by
  obtain ⟨d,hd,z,w,hh,hx,hy⟩ := h
  let T := Threshold.cutoff V
  have h₁ : (D.J:ℤ)*d ≤ (D.J:ℤ)*T :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hd) (Int.natCast_nonneg _)
  have h₂ : V.size < (w:ℤ)-z+V.D := hh.distant
  have h₃ := D.cash.unique
  have h₄ : (0:ℤ) ≤ (D.J:ℤ)*T := by positivity
  change 2*(((D.J+1+1+2*D.J:ℕ):ℤ)*T)+2*V.D < V.size at h₃
  push_cast at h₃
  rw [add_mul,add_mul,add_mul,one_mul,mul_assoc] at h₃
  rw [abs_le] at hx hy
  change x+T < y
  omega

theorem no_root (hp : Parent P Q wt) (hc : P.carry = ∅)
    (hn : P.length wt < Threshold.cutoff V)
    (hi : X ∈ traces Q.carry) (hx : Q.Copy wt X x) (he : D.event Q wt X x) : False := by
  obtain ⟨Y,hY,y,hy,hh⟩ := he
  obtain ⟨i,hi',h₁⟩ := hp.copy hi hx
  obtain ⟨j,hj',h₂⟩ := hp.copy hY hy
  rw [hc,inter_empty] at h₁ h₂
  have := D.outside hh
  omega

theorem free_root (hp : Parent P Q wt) (hc : P.carry = ∅)
    (hn : P.length wt < Threshold.cutoff V) : D.price Q wt = 0 := by
  have hh : D.sumLit Q wt = 0 := by
    refine sum_eq_zero fun X hi => ?_
    have he : Q.lit wt (D.event Q wt) X = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      exact D.no_root hp hc hn hi (Node.mem_lit.mp hx).1 (Node.mem_lit.mp hx).2
    simp only [he,card_empty,Nat.cast_zero]
  simp [price,hh]

theorem free_above (hn : ¬ Q.length wt < Threshold.cutoff V) : D.price Q wt = 0 :=
  ite_eq_right (fun hh => hn hh.1)

end
end Erdos1183.Tree.Sweep.Meter
