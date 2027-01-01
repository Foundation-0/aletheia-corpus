import UniversalDet.WeakTransfer
import UniversalDet.NoNewPlays
import UniversalDet.ForcingZFC

namespace CanonicalContinuum
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
noncomputable section
variable {M P R Q S K G T U p q r s x t τ : Z} {π : Z → Z}

/-- Restriction does not require the smaller order to be a suborder. -/
structure Exact (M P R Q S : Z) (π : Z → Z) : Prop where
  source : Base M P R
  target : Base M Q S
  graph : graphOn P π ∈ M
  maps : ∀ p ∈ P, π p ∈ Q
  mono : ∀ {p q}, relates R p q → relates S (π p) (π q)
  lift : ∀ {p q}, p ∈ P → relates S q (π p) → ∃ r, relates R r p ∧ π r = q

def project (Q S G : Z) (π : Z → Z) := Q.sep fun q => ∃ p ∈ G, relates S (π p) q

namespace Exact
variable (e : Exact M P R Q S π)
include e

theorem image (g : Generic M P R G) (h : p ∈ G) : π p ∈ project Q S G π :=
  mem_sep.mpr ⟨e.maps _ (g.cond _ h),p,h,e.target.reflexive (e.maps _ (g.cond _ h))⟩

theorem generic (g : Generic M P R G) : Generic M Q S (project Q S G π) := by
  have b := e.source
  have a := e.target
  have m := b.model
  constructor
  · obtain ⟨p,h⟩ := g.nonempty
    exact ⟨_,e.image g h⟩
  · exact fun _ h => sep_subset h
  · intro q h u hu le
    obtain ⟨_,p,hp,k⟩ := mem_sep.mp h
    exact mem_sep.mpr ⟨hu,p,hp,a.chain k le⟩
  · intro q h u k
    obtain ⟨_,p,hp,v⟩ := mem_sep.mp h
    obtain ⟨_,r,hr,w⟩ := mem_sep.mp k
    obtain ⟨s,hs,i,j⟩ := g.directed _ hp _ hr
    exact ⟨_,e.image g hs,a.chain (e.mono i) v,a.chain (e.mono j) w⟩
  · intro D hd d
    let E := P.sep fun p => ∃ q ∈ D, pair p q ∈ graphOn P π
    have code : Expressible (fun _ (v : Option (Fin 2) → Z) =>
        ∃ q ∈ v (some 0), pair (v none) q ∈ v (some 1)) := by firstOrder
    have hE : E ∈ M := code.sep m b.order.conditions ![D,graphOn P π]
      (by intro i; fin_cases i; exact hd; exact e.graph)
    have dense (p) (hp : p ∈ G) : ∃ r ∈ E, relates R r p := by
      have h := g.cond _ hp
      obtain ⟨q,hq,k⟩ := d.2.1 _ (e.maps _ h)
      obtain ⟨r,l,eq⟩ := e.lift h k
      have hr := b.left l
      exact ⟨r,mem_sep.mpr ⟨hr,q,hq,pair_graphOn.mpr ⟨hr,eq.symm⟩⟩,l⟩
    obtain ⟨r,hr,k⟩ := b.meet g hE dense
    obtain ⟨_,q,hq,eq⟩ := mem_sep.mp k
    exact ⟨_,e.image g hr,((pair_graphOn.mp eq).2 ▸ hq)⟩

end Exact

end
end CanonicalContinuum
