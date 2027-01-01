import UniversalDet.LimitClass
import UniversalDet.SuccessorClub

/-!
# Greatest joint extensions at arbitrary structural cuts

A structural cut need not itself pass the support test. Its carrier
contains every earlier set stage, by elementarity. To compare a fixed
pair in the stage at the cut, compare at each successor below it.
Thus the possibly smaller cut carrier suffices for splicing.
-/
namespace UniversalDet.Limit.Family
noncomputable section
open ZFSet Forcing Search.Code Iteration

variable {D p q A B t P R : Z} {S : Stages.Series} {r : Recurrence.Rule} {i j : Ord}

namespace System
variable (w : System r D S)
include w

theorem same (u : UnionOrder (presentation w.code) D P R) (l : Laws P R) :
    P = carrier D S ∧ R = relation D S := by
  have test (x : Z) (hx : x ∈ D) (y : Z) (hy : y ∈ D) :
      relates R x y ↔ relates (relation D S) x y :=
    (u.order _ hx _ hy).symm.trans (w.union.order _ hx _ hy)
  refine ⟨?_,?_⟩
  · ext x
    constructor
    · intro h
      exact (pair_mem_prod.mp (w.domain
        ((test _ (u.small h) _ (u.small h)).mp (l.2.1 _ h)))).1
    · intro h
      exact (pair_mem_prod.mp (l.1
        ((test _ (w.union.small h) _ (w.union.small h)).mpr (w.laws.2.1 _ h)))).1
  · ext x
    constructor
    · intro h
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp (l.1 h)
      exact (test _ (u.small ha) _ (u.small hb)).mp h
    · intro h
      obtain ⟨a,ha,b,hb,rfl⟩ := mem_prod.mp (w.domain h)
      exact (test _ (w.union.small ha) _ (w.union.small hb)).mpr h

theorem paste (hi : i.toZFSet ∈ D) :
    Successor.Paste (carrier D S) (relation D S) (S i).P (S i).R := by
  intro p hp q hq adm
  obtain ⟨j,lt,hj,pj⟩ := w.later hi hp
  have n := w.nested _ _ lt hj
  obtain ⟨x,hx,xp,xq,best⟩ := n.paste p pj q hq
    (fun a ha pa => adm a ha (w.incl hj pa))
  refine ⟨x,w.sub hj hx,w.incl hj xp,w.incl hj xq,?_⟩
  intro y hy yp yq
  obtain ⟨z,hz,yz,low,_⟩ := (w.projection hj).proj _ hy
  exact w.laws.2.2 _ _ _ yz (w.incl hj (best _ hz (low p pj yp) (low q (n.proj.sub hq) yq)))

theorem before (h : CutOrder (presentation w.code) D (carrier D S) (relation D S) i A B t)
    (lt : j < i) : (S j).P ⊆ A := by
  have m := h.union.model
  have hj := w.model.trans _ h.high (Ordinal.toZFSet_mem_toZFSet_iff.mpr lt)
  have hj' := rankIn_iff.mpr ⟨hj,(Ordinal.rank_toZFSet _).trans_lt lt⟩
  have eq := Recurrence.process_map w.code m w.model h.elem m.empty (isOrdinal_toZFSet _) hj'
    (isOrdinal_toZFSet j)
  have mem := (Recurrence.process_spec w.code m m.empty (isOrdinal_toZFSet _) hj').1
  simp only [id_eq,w.record _ hj] at eq
  rw [eq] at mem
  have p := fst_in m.trans (fst_in m.trans mem)
  intro x hx
  exact (Successor.carrier_iff w.union w.laws h).mpr
    ⟨w.sub hj hx,(rankIn_iff.mp (m.trans _ p hx)).2⟩

end System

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
  have l := (d.rel _ _).mpr ⟨hx,mi,(Stages.through_cut lt.le).mpr Stages.reflexive⟩
  have ma := s.before h lt m
  have b := adm _ ma (s.laws.2.2 _ _ _ px (s.incl h.high l))
  have a := (pair_mem_prod.mp (h.base.domain b)).1
  have u := s.reflects h.high hq mi (h.proj.incl _ a _ ma b)
  exact (Stages.through_cut lt.le).mp ((d.rel _ _).mp u).2.2 j (Order.lt_succ j)

theorem splices (u : UnionOrder (presentation w.code) D P R) (l : Laws P R) :
    Successor.Splices (presentation w.code) D P R := by
  have s := w.system
  obtain ⟨rfl,rfl⟩ := s.same u l
  intro a X Y z h p hp q hq adm
  have k := s.below h.high (h.proj.sub hq) (rankIn_iff.mp (h.union.small hq)).2
  exact s.paste h.high p hp q k (w.admits h k adm)

end Legal
end
end UniversalDet.Limit.Family
