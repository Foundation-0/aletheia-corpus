import ExteriorHigh.Semantics
namespace UniversalDet.ExteriorHigh
noncomputable section
open ZFSet Search.Code Search.Code.Small Foundations Limit
variable {M W X A Y U V T H P R g : Z} {π : Z → Z}

open Descriptive

set_option maxHeartbeats 2000000 in
theorem tree_expr : Expressible (fun M (v : Fin 4 → Z) =>
    Tree M (v 0) (v 1) (v 2) (v 3)) := by
  unfold Tree Node
  firstOrder

set_option maxHeartbeats 2000000 in
theorem ground_expr : Expressible (fun M (v : Fin 7 → Z) =>
    Ground M (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6)) := by
  unfold Ground Path Node
  firstOrder

theorem transport_tree (w : ModelsZF W) (m : ModelsZF M) (e : Map W M π)
    (hx : X ∈ W) (hu : U ∈ W) {t : tree (Letter X × Letter U)} (ht : treeZ t ∈ W)
    {Y : Z} (eq : π U = Y) :
    ∃ r : tree (Letter (π X) × Letter Y), treeZ r = π (treeZ t) := by
  subst Y
  have k := tree_expr.transfer e.elem e.left e.right ![omegaZ,X,U,treeZ t] (by
    intro i; fin_cases i
    · exact e.omega
    · exact hx
    · exact hu
    · exact ht)
  have h : Tree M (π omegaZ) (π X) (π U) (π (treeZ t)) := k.mp (tree_code w hx hu t)
  rw [e.fix] at h
  exact read_tree m (e.elem.maps hx) (e.elem.maps hu) h

theorem transport_ground (e : Map W M π)
    (hx : X ∈ W) (ha : A ∈ W) (hu : U ∈ W) (hv : V ∈ W) (ht : T ∈ W) (hh : H ∈ W) :
    Ground W omegaZ X A U V T H ↔ Ground M omegaZ (π X) (π A) (π U) (π V) (π T) (π H) := by
  have k := ground_expr.transfer e.elem e.left e.right ![omegaZ,X,A,U,V,T,H] (by
    intro i; fin_cases i
    · exact e.omega
    · exact hx
    · exact ha
    · exact hu
    · exact hv
    · exact ht
    · exact hh)
  change Ground W omegaZ X A U V T H ↔
    Ground M (π omegaZ) (π X) (π A) (π U) (π V) (π T) (π H) at k
  rwa [e.fix] at k

theorem lift (w : ModelsZF W) (m : ModelsZF M) (e : Map W M π)
    (hx : X ∈ W) (ha : A ∈ W) {μ ν : Ord} (hμ : μ.toZFSet ∈ W) (eq : π μ.toZFSet = ν.toZFSet)
    (h : AtBound W X A μ) : AtBound M (π X) (π A) ν := by
  obtain ⟨α,β,a,b,t,⟨p,q⟩,r,f⟩ := h
  obtain ⟨s,u⟩ := transport_tree w m e hx a p (e.ord a)
  obtain ⟨z,v⟩ := transport_tree w m e hx b q (e.ord b)
  have c := (transport_ground e hx ha a b p q).mp ((ground_iff w hx a b t).mpr r)
  have d := (transport_forced w m e hμ hx a b p q).mp f
  rw [e.ord a,e.ord b,← u,← v] at c d
  rw [eq] at d
  have ha' := e.elem.maps a
  have hb' := e.elem.maps b
  rw [e.ord a] at ha'
  rw [e.ord b] at hb'
  let t' : PairTrees (Letter (π X)) (Letter (up π α).toZFSet) (Letter (up π β).toZFSet) := ⟨s,z⟩
  exact ⟨_,_,ha',hb',t',⟨u.symm ▸ e.elem.maps p,v.symm ▸ e.elem.maps q⟩,
    (ground_iff m (e.elem.maps hx) ha' hb' t').mp c,d⟩

end
end UniversalDet.ExteriorHigh
