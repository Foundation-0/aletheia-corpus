import UniversalDet.SuccessorIntersection
import UniversalDet.IterationFactor
import UniversalDet.IterationAction

/-!
# The splicing requirement for bounded indices

In the preorder, a refinement of a prefix and the original condition
have a greatest lower bound. It is enough that there is one, without
uniqueness or a canonical choice of the code. This property is first
order in two set orders and hence passes to the countable presentation.
-/
namespace UniversalDet.Successor
noncomputable section
open ZFSet Search.Code Forcing Iteration
variable {P R A S U V : Z}

def Admits (A R S p q : Z) :=
  ∀ a ∈ A, relates R p a → relates S q a

def Greatest (P R p q x : Z) :=
  relates R x p ∧ relates R x q ∧ ∀ r ∈ P, relates R r p → relates R r q → relates R r x

def Paste (P R A S : Z) :=
  ∀ p ∈ P, ∀ q ∈ A, Admits A R S p q → ∃ x ∈ P, Greatest P R p q x

theorem paste_transfer {π : Z → Z} (c : Limit.Map U V π)
    (hp : P ∈ U) (hr : R ∈ U) (ha : A ∈ U) (hs : S ∈ U) :
    Paste P R A S ↔ Paste (π P) (π R) (π A) (π S) := by
  have code : Expressible (fun _ (v : Fin 4 → Z) => Paste (v 0) (v 1) (v 2) (v 3)) := by
    unfold Paste Admits Greatest relates
    firstOrder
  have hv : InModel U ![P,R,A,S] := by
    intro i; fin_cases i; exact hp; exact hr; exact ha; exact hs
  exact code.transfer c.elem c.left c.right _ hv

section
open Iteration.Frame
variable {I : Type*} [Preorder I] {T : Frame Ord I Z Z} {D : Z} {C : Coding D T} {b : Ord}

theorem splicing (m : ModelsZF D) (a : Alphabet C) (h : T.Presentation)
    (hb : b < T.endPt) :
    Paste C.poset a.relation (a.earlier b) (restricted a (a.earlier b)) := by
  intro p hp q hq fits
  obtain ⟨u,rfl⟩ := C.range _ hp
  obtain ⟨v,rfl⟩ := C.range _ (mem_sep.mp hq).1
  have proj := (a.earlier_iff hb v).mp hq
  have le : v ≤ T.proj b u := by
    apply (a.relates_code _ _).mp
    exact ((restrictedOrder_iff a).mp (fits _ ((a.earlier_iff hb _).mpr
      (proj_proj h le_rfl hb.le u)) ((a.relates_code _ _).mpr (h.proj_le hb.le _)))).1
  obtain ⟨r,rp,e,f⟩ := paste h (C.spliceNative h (fun _ k => splice_ground m a k)) hb.le le
  have eq : T.proj b r = v := (e b le_rfl).trans proj
  have rq : r ≤ v := (h.proj_le hb.le r).trans_eq eq
  refine ⟨C.code r,a.contains _,(a.relates_code _ _).mpr rp,(a.relates_code _ _).mpr rq,?_⟩
  intro z hz zp zq
  obtain ⟨w,rfl⟩ := C.range _ hz
  have wu := (a.relates_code _ _).mp zp
  have wv := (a.relates_code _ _).mp zq
  apply (a.relates_code _ _).mpr
  suffices w ≤ T.proj T.endPt r by rwa [h.last] at this
  apply (concrete_order h le_rfl w r).mpr
  intro i hi g hg hw
  by_cases lt : i < b
  · have same := proj_read h hb.le r lt
    rw [eq] at same
    rw [← same]
    exact (concrete_order h hb.le w v).mp (wv.trans (h.proj_le hb.le v)) i lt g hg hw
  · rw [f i (le_of_not_gt lt) hi]
    exact (concrete_order h le_rfl w u).mp (wu.trans (h.proj_le le_rfl u)) i hi g hg hw

end
end
end UniversalDet.Successor
