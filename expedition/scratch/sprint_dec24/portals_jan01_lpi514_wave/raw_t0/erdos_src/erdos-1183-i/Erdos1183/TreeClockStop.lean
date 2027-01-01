import Erdos1183.TreeGridLoss

/-! The same padded and conic choices supply the heavy decision.
No further grid test on the incoming product is needed. -/

namespace Erdos1183.Tree.Compare.Clock
open Finset Terminal Terminal.Neighbourhood Terminal.Run Recipe.Tuning Growth Growth.Design
open Incoming Remote
open scoped Classical
noncomputable section

variable {H B c e s u n w l a b k C m t : ℕ} {R : Recipe.Tuning}
    {v : Kit H}

structure Pay (R : Recipe.Tuning) (u t s k C : ℕ) : Prop where
  pos : 0 < t
  peak : R.A = sliceBase R.B (stopRate t)
  small : t ≤ u
  basis : sliceBase R.B (stopRate t) ≤ u
  lower : sliceStart R.B (stopRate t) ≤ count s
  quote : C ≤ u
  fibre : fibreCost k 1 ≤ u

namespace Good
variable (z : Good H B c n u w e s) (h : R.Large n u w l)

def stop (z : Good H B c n u w e s) (h : R.Large n u w l)
    (ht : Pay R u t s k C) (hw : Horizon v m e a b n) :
    (z.plan h a b k C).StopPlan v m t where
  ratio := R.B
  M := side u (lg n)
  T := depth u (lg n)
  L := R.B*lg n
  A := depth u (lg n)
  i := Clock.level u
  a := a
  l := b
  k := k
  C := C
  pos := R.capRatio
  peaks := by
    change lg n/R.A = lg n/sliceBase R.B (stopRate t)
    rw [ht.peak]
  grid := scale h
  bound := le_rfl
  save := save h (cost_aux (le_trans (by decide) h.big) z.budget).2.1
  slow := slow h z.budget (cost_aux (le_trans (by decide) h.big) z.budget).2.1 ht.basis
  depth := ht.lower
  window := hw
  floor := z.floor h ht.quote ht.fibre
  many := z.many h ht.pos ht.small

end Good
end
end Erdos1183.Tree.Compare.Clock

