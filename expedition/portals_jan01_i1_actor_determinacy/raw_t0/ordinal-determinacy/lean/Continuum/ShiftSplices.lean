import Continuum.ShiftReal

/- Adapted from UniversalDet.LimitSplice for the mixed prefix tests. -/
namespace CanonicalContinuum.Flat.Shift
noncomputable section
open UniversalDet UniversalDet.Iteration UniversalDet.Iteration.Frame ZFSet Order
local notation "Ord" => UniversalDet.Ord

open UniversalDet.Limit UniversalDet.Forcing UniversalDet.Search.Code
open UniversalDet.Limit.Family (carrier relation presentation)
variable {D p q A B t P R : Z} {S : Stages.Series} {r : Recurrence.Rule} {i j : Ord}


namespace Legal
variable (w : Legal r D S)
include w

theorem admits (h : CutOrder (presentation w.code) D (carrier D S) (relation D S) i A B t)
    (hq : q ∈ (S i).P) (adm : Successor.Admits A (relation D S) B p q) :
    Successor.Admits (S i).P (relation D S) (S i).R p q := by
  have s := w.system
  have c := w.prior _ h.high
  have d := w.actual h.high
  intro x hx px
  have k := (d.carrier _).mp hx
  refine (d.rel _ _).mpr ⟨hq,hx,?_⟩
  intro j hj
  have lt : j+1 < i := h.limit.succ_lt hj
  have m := c.projects k lt
  have mi := d.sub c lt m
  have l := (d.rel _ _).mpr ⟨hx,mi,(Block.through_cut lt.le).mpr Block.reflexive⟩
  have ma := s.before h lt m
  have b := adm _ ma (s.laws.2.2 _ _ _ px (s.incl h.high l))
  have a := (pair_mem_prod.mp (h.base.domain b)).1
  have u := s.reflects h.high hq mi (h.proj.incl _ a _ ma b)
  exact (Block.through_cut lt.le).mp ((d.rel _ _).mp u).2.2 j (Order.lt_succ j)

theorem splices (u : UnionOrder (presentation w.code) D P R) (l : Laws P R) :
    Successor.Splices (presentation w.code) D P R := by
  have s := w.system
  obtain ⟨rfl,rfl⟩ := s.same u l
  intro a X Y z h p hp q hq adm
  have k := s.below h.high (h.proj.sub hq) (rankIn_iff.mp (h.union.small hq)).2
  exact s.paste h.high p hp q k (w.admits h k adm)

end Legal

end
end CanonicalContinuum.Flat.Shift
