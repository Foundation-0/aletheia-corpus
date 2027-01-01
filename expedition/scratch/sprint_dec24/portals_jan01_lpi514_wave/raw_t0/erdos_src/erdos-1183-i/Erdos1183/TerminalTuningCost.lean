import Erdos1183.TerminalTuning
import Erdos1183.TerminalGrade
import Erdos1183.TerminalRecursion
import Erdos1183.TerminalLocal
import Erdos1183.TerminalRunInput

/-! Elementary polynomial bounds uniform in all the scale choices. -/

namespace Erdos1183.Terminal.Run.Recipe.Tuning
open Finset Giant
open scoped Classical
noncomputable section

def Within (u x d : ℕ) := x ≤ u^d

variable {R : Tuning} {n u w l x y d e g p Q : ℕ}

namespace Within

theorem lift (hx : Within u x d) (hu : 0 < u) (he : d ≤ e) :
    Within u x e := Nat.le_trans hx (Nat.pow_le_pow_right hu he)

theorem unit (hx : x ≤ u) : Within u x 1 := by simpa [Within] using hx

theorem mul (hx : Within u x d) (hy : Within u y e) :
    Within u (x*y) (d+e) := by
  unfold Within
  rw [pow_add]
  exact Nat.mul_le_mul hx hy

theorem add (hx : Within u x d) (hy : Within u y e) (hu : 2 ≤ u) :
    Within u (x+y) (max d e + 1) := by
  have hp : 0 < u := by omega
  have h := Nat.add_le_add (hx.lift hp (le_max_left d e)) (hy.lift hp (le_max_right d e))
  rw [← two_mul] at h
  unfold Within
  rw [pow_succ']
  exact h.trans (Nat.mul_le_mul_right _ hu)

theorem small (hx : Within u x d) (hp : 0 < u) (hd : d ≤ 64) (hw : u^64 ≤ w) :
    x ≤ w := Nat.le_trans (hx.lift hp hd) hw

theorem cost (hu : 32 ≤ u) (hq : Q ≤ u) (hg : g ≤ u^2)
    (hc : p ≤ u^10) :
    Within u (localCost Q g (u^6)) 20 ∧ Within u (boundaryCost g p) 20 := by
  have hu' : 2 ≤ u := by omega
  have hp : 0 < u := by omega
  have h₁ := unit (by omega : 1 ≤ u)
  have h₂ := unit (by omega : 16 ≤ u)
  have h₃ := unit hu
  have ha : Within u Q 1 := unit hq
  have hb : Within u g 2 := hg
  have ht : Within u (u^6) 6 := le_rfl
  have he : Within u p 10 := hc
  have hd := hb.add h₁ hu'
  have hi := (ha.mul ha).mul ht
  have hj := hd.mul (h₂.mul hb |>.mul (he.add h₁ hu'))
  have hz := hd.mul (h₃.mul hb) |>.mul (((ha.mul ha).add (ha.mul hb) hu').add h₁ hu')
  have hm := hz.add h₁ hu'
  have ho := h₁.add (hd.mul (ha.add (ha.mul ht) hu')) hu'
  have hs := (h₁.add (hb.add hm hu') hu').add (ha.mul ho) hu'
  exact ⟨((hd.mul (hi.add hi hu')).add hs hu').lift hp (by decide),
    hj.lift hp (by decide)⟩

end Within

namespace Large
variable (h : R.Large n u w l)
include h

theorem g_small : 64*u ≤ u^2 := by
  rw [sq]; exact Nat.mul_le_mul_right _ (le_trans (by decide) h.big)

theorem p_small : 2*u^7+2 ≤ u^10 := by
  have hs : 2 ≤ u := le_trans (by decide) h.big
  have hu := Within.unit hs
  have hx : Within u (u^7) 7 := le_rfl
  exact ((hu.mul hx).add hu hs).lift h.pos (by decide)

theorem extra : (R.atSize n u w l).extra ≤ w := by
  have hu : 2 ≤ u := le_trans (by decide) h.big
  obtain ⟨ha,hb⟩ := Within.cost (le_trans (by decide) h.big) h.Q h.g_small h.p_small
  have hg : Within u (64*u) 2 := h.g_small
  exact (((hb.add ha hu).add hg hu).add hb hu).small h.pos (by decide) h.slow

theorem g_le : 64*u ≤ w :=
  h.g_small.trans ((Nat.pow_le_pow_right h.pos (by decide : 2 ≤ 64)).trans h.slow)

theorem slack : (R.atSize n u w l).slack ≤ 10*w := by
  have hh := h.extra
  unfold Recipe.extra runCost at hh
  unfold Recipe.slack runSlack
  omega

theorem free : let P := R.atSize n u w l
    64*(P.slack+(P.slack+1)*P.slack+boundaryCost P.g P.big+P.g) ≤ P.b := by
  let P := R.atSize n u w l
  have hv : boundaryCost P.g P.big+P.g ≤ w := by
    have hh := h.extra
    unfold Recipe.extra runCost at hh
    dsimp [P]
    omega
  have hs : P.slack ≤ 10*w := h.slack
  have hw : 16384 ≤ w := le_trans (by decide) h.bits
  have hh : P.slack+1 ≤ 11*w := by omega
  have hz : w ≤ w^2 := Nat.le_self_pow (by decide) _
  have hc : (P.slack+1)*P.slack ≤ 110*w^2 :=
    (Nat.mul_le_mul hh hs).trans (le_of_eq (by ring))
  have hu : 16384*w^2 ≤ w^3 :=
    (Nat.mul_le_mul_right _ hw).trans (by rw [← pow_succ'])
  apply le_trans _ h.enough
  change 64*(P.slack+(P.slack+1)*P.slack+boundaryCost P.g P.big+P.g) ≤ w^3
  omega

end Large
end
end Erdos1183.Terminal.Run.Recipe.Tuning
