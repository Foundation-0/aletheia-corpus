import ExteriorHigh.Exterior
namespace UniversalDet.ExteriorHigh
noncomputable section
open ZFSet Search.Code Search.Code.Small Foundations Limit
variable {M W X A Y U V T H P R g : Z} {π : Z → Z}

open Descriptive Foundations.Tower Companion
variable {K L B I C F D O Q S Z' a b p q r i j k n o y z f x : Z} {χ μ : Ord} {ι : Type}

def Bundle (M O μ X A : Z) :=
  ∃ U ∈ M, ∃ V ∈ M, ∃ T ∈ M, ∃ H ∈ M,
    Listing.OrdinalTest U ∧ Listing.OrdinalTest V ∧ Tree M O X U T ∧ Tree M O X V H ∧
    Ground M O X A U V T H ∧ Test M O μ X U V T H

set_option maxHeartbeats 4000000 in
theorem bundle_code : Expressible (fun M (v : Fin 4 → Z) => Bundle M (v 0) (v 1) (v 2) (v 3)) := by
  unfold Bundle
  iterate 4 apply Expressible.bound
  iterate 2 apply Expressible.conj (by unfold Listing.OrdinalTest;firstOrder)
  iterate 2 apply Expressible.conj (by unfold Tree Node;firstOrder)
  apply Expressible.conj (by unfold Ground Path Node;firstOrder)
  unfold Test
  apply Expressible.univ
  apply Expressible.univ
  apply Expressible.impl
  · unfold Small Bound.Lottery.valid Onto
    firstOrder
  apply Expressible.boundedAll
  apply exhibit_code

theorem bundle_iff (m : ModelsZF M) (hx : X ∈ M) :
    Bundle M omegaZ μ.toZFSet X A ↔ AtBound M X A μ := by
  constructor
  · rintro ⟨U,u,V,v,T,i,H,j,c,d,r,s,g,f⟩
    have e := (Listing.ordinal_iff.mp c).toZFSet_rank_eq
    have k := (Listing.ordinal_iff.mp d).toZFSet_rank_eq
    refine ⟨U.rank,V.rank,e.symm ▸ u,k.symm ▸ v,?_⟩
    rw [e,k]
    obtain ⟨t,rfl⟩ := read_tree m hx u r
    obtain ⟨b,rfl⟩ := read_tree m hx v s
    let l : PairTrees (Letter X) (Letter U) (Letter V) := ⟨t,b⟩
    exact ⟨l,⟨i,j⟩,(ground_iff m hx u v l).mp g,(test_iff m hx u v i j).mp f⟩
  rintro ⟨α,β,u,v,t,⟨i,j⟩,g,f⟩
  exact ⟨_,u,_,v,_,i,_,j,Listing.ordinal_iff.mpr (isOrdinal_toZFSet α),
    Listing.ordinal_iff.mpr (isOrdinal_toZFSet β),tree_code m hx u _,tree_code m hx v _,
    (ground_iff m hx u v t).mpr g,(test_iff m hx u v i j).mpr f⟩

theorem reflect_pairs (w : ModelsZF W) (m : ModelsZF M) (e : Map W M π)
    (hx : X ∈ W) (ha : A ∈ W) (h : Absolute M (π X) (π A)) :
    Absolute W X A := by
  intro μ i
  have c := bundle_code.transfer e.elem e.left e.right ![omegaZ,μ.toZFSet,X,A] (by
    intro j;fin_cases j;exact w.omega_mem;exact i;exact hx;exact ha)
  change Bundle W omegaZ μ.toZFSet X A ↔ Bundle M (π omegaZ) (π μ.toZFSet) (π X) (π A) at c
  have j := e.elem.maps i
  rw [e.fix,e.ord i] at c
  rw [e.ord i] at j
  exact (bundle_iff w hx).mp (c.mpr ((bundle_iff m (e.elem.maps hx)).mpr (h _ j)))

end
end UniversalDet.ExteriorHigh
