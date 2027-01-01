import Foundations.PovedaRequirements

/-! A directed family of conditions on the image forcing. Conditions
may be required to satisfy any additional ground club of requirements
as long as the club consists of basic samples. -/
namespace UniversalDet.Foundations.Poveda
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}

structure Site (M : Z) (κ : Ord) (U P : Z) : Prop where
  levels : Levels M U
  sub : rankIn M κ ⊆ U
  club : ClosedUnbounded M U P
  basic : ∀ a ∈ P, Basic U a

variable (w : Founded M κ g)

structure Point (w : Founded M κ g) (U P S : Z) : Prop where
  member : S ∈ M
  sub : S ⊆ U
  small : SmallSet M (rankIn M κ) S
  segment : Segment (rankIn M κ) S
  cond : imageSupport w.map S ∈ w.map P

theorem Site.supply (s : Site M κ U P) (unb : UnboundedSupercompacts M)
    (r : Requested M κ T) (l : T ⊆ U) : ∃ S, Point w U P S ∧ T ⊆ S := by
  have m := w.model.1
  obtain ⟨y,hy,k⟩ := r
  obtain ⟨η,ζ,v,_,_,h⟩ := Focus.make m w.card unb (Magidor.cut m w.card).empty
    (m.ordered (m.ordered s.levels.member s.club.member) hy)
  obtain ⟨e,b⟩ := v.split h
  obtain ⟨⟨X,hx,rfl⟩,C,hc,rfl⟩ := v.split e
  have a := v.club hx hc s.club
  have xm := rankIn_iff.mpr ⟨low hx,(rankIn_iff.mp hx).2.trans v.small⟩
  have j := v.graph_in hx
  have u := v.acts hx
  obtain ⟨d,z⟩ := direct_mem m (low hx) s.levels.member j u
  refine ⟨_,⟨d,z,⟨_,xm,_,j,direct_onto _ _⟩,v.segment hx s.sub,?_⟩,?_⟩
  · exact push_seed w d j s.club.member (w.toRun.club xm a) (direct_onto _ _)
      (push_direct v.j a.domain (fun _ t => v.direct hx hc a.domain t))
  exact fun x t => v.includes hx _ (l t) (k _ _ v b _ t)

theorem Site.through (s : Site M κ U P) (unb : UnboundedSupercompacts M)
    (h : x ∈ U) : ∃ S, Point w U P S ∧ x ∈ S := by
  obtain ⟨S,u,l⟩ := s.supply w unb (Requested.point (κ := κ)
    (w.model.1.trans _ s.levels.member h)) (fun _ k => (mem_singleton.mp k).symm ▸ h)
  exact ⟨_,u,l (mem_singleton.mpr rfl)⟩

theorem subset_seed (j : Z → Z) (k : S ⊆ T) : imageSupport j S ⊆ imageSupport j T := by
  intro x hx
  obtain ⟨i,rfl⟩ := mem_range.mp hx
  exact mem_range.mpr ⟨⟨_,k i.property⟩,rfl⟩

theorem Point.extends (p : Point w U P S) (q : Point w U P T) (l : S ⊆ T) :
    EndExtends (w.map (rankIn M κ)) (imageSupport w.map S) (imageSupport w.map T) := by
  refine ⟨fun _ k => subset_seed w.map l k,?_⟩
  intro Y hy v x hx r
  obtain ⟨a,rfl⟩ := mem_range.mp hy
  obtain ⟨b,rfl⟩ := mem_range.mp hx
  have m := w.model.1
  have am := m.trans _ p.member a.property
  have bm := m.trans _ q.member b.property
  have k := (w.elem.mem am (m.rank_mem w.card.2.1.1)).mpr v
  exact mem_range.mpr ⟨⟨_,p.segment _ a.property k _ ((w.elem.mem bm am).mpr r)⟩,rfl⟩

theorem Site.joint (s : Site M κ U P) (unb : UnboundedSupercompacts M)
    (p : Point w U P S) (q : Point w U P T) :
    ∃ Y, Point w U P Y ∧ S ⊆ Y ∧ T ⊆ Y := by
  have m := w.model.1
  have a := (p.small.request m p.member).both m (q.small.request m q.member)
  obtain ⟨Y,r,h⟩ := s.supply w unb a (by
    intro y hy
    exact (mem_union.mp hy).elim (fun t => p.sub t) (fun t => q.sub t))
  exact ⟨_,r,fun _ t => h (mem_union.mpr (.inl t)),fun _ t => h (mem_union.mpr (.inr t))⟩

end
end UniversalDet.Foundations.Poveda
