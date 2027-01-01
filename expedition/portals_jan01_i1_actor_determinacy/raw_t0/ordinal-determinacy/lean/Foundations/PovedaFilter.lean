import Foundations.PovedaSelection

/-! The upward closure of the image points is generic for a
countably closed order in the ultrapower. Its union is the full
pointwise image, with no extraneous elements. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
variable (w : Founded M κ g)

def canonical (w : Founded M κ g) (U P : Z) :=
  (w.map P).sep fun p => ∃ S, Point w U P S ∧ relates (relation w P) (imageSupport w.map S) p

theorem Point.mem (h : Point w U P S) : imageSupport w.map S ∈ canonical w U P :=
  mem_sep.mpr ⟨h.cond,_,h,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨h.cond,h.cond⟩,
    fun _ z => z,fun _ _ _ _ t _ => t⟩⟩

theorem Site.generic (s : Site M κ U P) (unb : UnboundedSupercompacts M) :
    Generic w.target (w.map P) (relation w P) (canonical w U P) := by
  have b := s.base w
  refine ⟨?_,fun _ h => (mem_sep.mp h).1,?_,?_,?_⟩
  · obtain ⟨S,h,_⟩ := s.through w unb s.levels.empty
    exact ⟨_,h.mem w⟩
  · intro p hp q hq r
    obtain ⟨S,h,k⟩ := (mem_sep.mp hp).2
    exact mem_sep.mpr ⟨hq,_,h,b.chain k r⟩
  · intro p hp q hq
    obtain ⟨S,h,k⟩ := (mem_sep.mp hp).2
    obtain ⟨T,v,l⟩ := (mem_sep.mp hq).2
    obtain ⟨Y,y,t,u⟩ := s.joint w unb h v
    exact ⟨_,y.mem w,b.chain (pair_filterPairs.mpr
      ⟨pair_mem_prod.mpr ⟨y.cond,h.cond⟩,h.extends w y t⟩) k,b.chain (pair_filterPairs.mpr
        ⟨pair_mem_prod.mpr ⟨y.cond,v.cond⟩,v.extends w y u⟩) l⟩
  intro D hd d
  obtain ⟨S,h,k⟩ := s.meet w unb hd d.2.1
  exact ⟨_,h.mem w,k⟩

theorem Site.union (s : Site M κ U P) (unb : UnboundedSupercompacts M) :
    ⋃₀ (canonical w U P) = imageSupport w.map U := by
  ext z
  constructor
  · intro h
    obtain ⟨p,hp,t⟩ := mem_sUnion.mp h
    obtain ⟨S,r,l⟩ := (mem_sep.mp hp).2
    exact subset_seed w.map r.sub ((pair_filterPairs.mp l).2.1 _ t)
  intro h
  obtain ⟨x,rfl⟩ := mem_range.mp h
  obtain ⟨S,p,l⟩ := s.through w unb x.property
  exact mem_sUnion.mpr ⟨_,p.mem w,mem_range.mpr ⟨⟨_,l⟩,rfl⟩⟩

theorem end_closed (c : ClosedUnbounded M U P) (K : Z) :
    LiteralClosed M P (endSteps K P) := by
  intro f hf e
  let v := fun i => (f i).val
  have z (i) : EndExtends K (v i) (v (i+1)) := (pair_filterPairs.mp (e i)).2
  have k := c.closed v hf (fun i => (f i).property) (fun i _ => (z i).1 _)
  exact ⟨_,k,fun i => pair_filterPairs.mpr
    ⟨pair_mem_prod.mpr ⟨k,(f i).property⟩,EndExtends.limit z i⟩⟩

theorem Site.image_club (s : Site M κ U P) :
    ClosedUnbounded w.target (w.map U) (w.map P) :=
  Persist.club_image w.model.1 w.image w.model_target.1 s.levels.member s.club

theorem Site.closed (s : Site M κ U P) :
    LiteralClosed w.target (w.map P) (relation w P) :=
  end_closed (s.image_club w) _

end
end UniversalDet.Foundations.Poveda
