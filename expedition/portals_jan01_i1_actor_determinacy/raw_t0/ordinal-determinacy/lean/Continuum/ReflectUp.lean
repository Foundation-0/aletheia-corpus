import Continuum.JointSupply

/- Strengthen the read-only lifting calculation at a reflecting cut.
   Keep the full graph before restricting to an arbitrary lower rank. -/
namespace CanonicalContinuum.Reuse
noncomputable section
open UniversalDet ZFSet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Limit
local notation "Ord" => UniversalDet.Ord
variable {s : Forcing.Presentation} {M N U D W P R A S t X Y z G H : Z}
    {B : Ord → Prop} {α η δ b jmp d : Ord} {j : Z → Z}
local notation "V₁" => extension D G

open UniversalDet.Foundations UniversalDet.Foundations.Preserve

theorem reflect_up (w : Reflects D b) (f : Base D P R) (g : Generic D P R G)
    (p : P.rank < b) (r : R.rank < b) : Reflects V₁ b := by
  have hp := rankIn_iff.mpr ⟨f.order.conditions,p⟩
  have hr := rankIn_iff.mpr ⟨f.order.order,r⟩
  obtain ⟨a,t⟩ := Preserve.restrict f g w.2.1 Preserve.low hp hr
  have h : SameOrder (rankIn D b) D P R G id := ⟨a,f,t,g,w.2.2,rfl,rfl,fun _ _ => rfl⟩
  refine ⟨f.ground g w.1,cut_zf f g w.2.1 hp hr,?_⟩
  rw [← ext_cut f g w.2.1 hp hr]
  constructor
  · intro x v
    obtain ⟨y,z,rfl⟩ := (eval_extension _ _ _).mp v
    exact (eval_extension _ _ _).mpr ⟨_,Preserve.low z,rfl⟩
  intro n φ v u
  choose y d e using fun i => (eval_extension _ _ _).mp (u i)
  have eq : val G ∘ y = v := funext e
  have z := h.transfer φ d
  rw [Function.id_comp,eq] at z
  exact z

theorem lift_link (f : Base D P R) (g : Generic D P R G) (p : P.rank < δ) (r : R.rank < δ)
    (l : δ < b) (e : b < jmp) (a : b.toZFSet ∈ D) (z : d.toZFSet ∈ D)
    (w : Seed.Link D (rankIn D b) (rankIn D d) δ jmp j) :
    ∃ q, Seed.Link V₁ (rankIn V₁ b) (rankIn V₁ d) δ jmp q ∧
      ∀ α < b, q α.toZFSet = j α.toZFSet := by
  have v := w.critical
  have h := fixes v.source v.target v.elem l v.fixed
  have k := h P f.order.conditions p
  have u := h R f.order.order r
  have hp := w.low f.order.conditions p
  have hr := w.low f.order.order r
  obtain ⟨a₁,g₁⟩ := Preserve.restrict f g v.source Preserve.low hp hr
  obtain ⟨a₂,g₂⟩ := Preserve.restrict f g v.target Preserve.low (w.nested hp) (w.nested hr)
  have t : SameOrder (rankIn D b) (rankIn D d) P R G j :=
    ⟨a₁,a₂,g₁,g₂,v.elem,k,u,fun _ b => h _ (f.point b) ((rank_lt_of_mem b).trans p)⟩
  obtain ⟨q,s,c,_,o⟩ := lift_internal f g a z t w.graph
  have i := reflect_up ⟨a,v.source,w.leftCut⟩ f g (p.trans l) (r.trans l)
  have y := reflect_up ⟨z,v.target,w.rightCut⟩ f g (rankIn_iff.mp (w.nested hp)).2
    (rankIn_iff.mp (w.nested hr)).2
  have same (α : Ord) (x : α < b) :=
    o _ (rankIn_iff.mpr ⟨Limit.Packing.low f.model a x,(Ordinal.rank_toZFSet _).trans_lt x⟩)
  exact ⟨q,make (f.zf g) i y l e s c
    (fun i a => (same i (a.trans l)).trans (v.fixed i a)) ((same δ l).trans w.height),same⟩

end
end CanonicalContinuum.Reuse
