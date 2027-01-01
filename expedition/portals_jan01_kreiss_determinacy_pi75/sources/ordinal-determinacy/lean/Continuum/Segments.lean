import Continuum.MatrixRead
namespace CanonicalContinuum.Coding
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Matrix
noncomputable section
variable {M I R K C D B E F G J H U V X A L x y z t u i j a b c : Z}

variable {κ : UniversalDet.Ord} {p q r s T : Z}
local notation "λ₀" => κ.toZFSet
local notation "P₀" => poset M I R λ₀ I
local notation "S₀" => inclusion P₀

local notation "A₀" => prod I λ₀
local notation "L₀" => order I R λ₀
local notation "F₀" => space M A₀

variable {W Y : Z}
local notation "Q₀" => preserving M I R λ₀ C B H
local notation "U₀" => assignments M I H

def segment (I H t : Z) := t ∩ prod I H

theorem segment_agrees (I H t : Z) : Matrix.Agree (prod I H) (segment I H t) t :=
  fun _ i => mem_inter.trans (and_iff_left i)

theorem segment_mem (m : ModelsZF M) (i : I ∈ M) (h : H ∈ M) (a : t ∈ M) :
    segment I H t ∈ assignments M I H :=
  in_space.mpr ⟨fun _ v => (mem_inter.mp v).2,m.intersection a (m.product i h)⟩

theorem segment_eq (e : Matrix.Agree (prod I H) t u) : segment I H t = segment I H u := by
  ext x
  exact mem_inter.trans ((and_congr_left (fun a => e _ a)).trans mem_inter.symm)

theorem Pins.branch (a : Pins I H E t) (s : E ⊆ B) (C : Z) :
    E ⊆ branchAt I C B H t :=
  fun _ v => branchAt_iff.mpr ⟨s v,fun _ i => a _ v _ (prod_sub (fun _ k => k)
    (fun _ k => (mem_inter.mp k).2) i)⟩

theorem Pins.projected (a : Pins I H B t) (s : H ⊆ K) (sub : J ⊆ I) :
    Pins J H (cut M I K J B) t := by
  intro y hy
  obtain ⟨_,x,hx,u⟩ := mem_projectBody.mp hy
  intro z hz
  obtain ⟨j,hj,b,hb,rfl⟩ := mem_prod.mp hz
  exact (u _ (pair_mem_prod.mpr ⟨hj,s hb⟩)).trans (a _ hx _ (pair_mem_prod.mpr ⟨sub hj,hb⟩))

namespace Arena
variable (d : Arena M I R κ)
include d

theorem segment_ground (g : Generic M P₀ S₀ G) (h : H ∈ λ₀) :
    segment I H (realized I λ₀ G) ∈ assignments M I H := by
  obtain ⟨p,hp⟩ := g.nonempty
  obtain ⟨y,v,e⟩ := d.traces g h hp
  rw [← segment_eq e]
  exact segment_mem d.base.model d.toBoard.all.1 (d.base.model.trans _ d.levels h)
    (in_space.mp (pos_space (g.cond _ hp) v)).2

theorem hits_branch (g : Generic M P₀ S₀ G) (h : H ∈ λ₀) (hp : B ∈ G)
    (b : Stage M I R κ C B) :
    branchAt I C B H (segment I H (realized I λ₀ G)) ∈ G := by
  obtain ⟨p,v,f⟩ := d.prefix_lock g h
  obtain ⟨r,a,l,k⟩ := g.directed _ v _ hp
  have w := (f.sub (below_iff.mp l).2.2).change
    (u := segment I H (realized I λ₀ G)) (fun _ i => (segment_agrees I H _ _ i).symm)
  have q := (d.branch b h (d.assignment h (d.segment_ground g h))).cond
  exact g.upward _ a _ q (below_iff.mpr ⟨g.cond _ a,q,w.branch (below_iff.mp k).2.2 C⟩)

theorem cut_realized (g : Generic M P₀ S₀ G) (j : Region M I R J) :
    Matrix.Agree (prod J λ₀)
      (realized I λ₀ (project (poset M I R λ₀ J) (inclusion (poset M I R λ₀ J)) G
        (cut M I λ₀ J))) (realized I λ₀ G) := by
  have e := d.restricts j
  have f := e.generic g
  intro z hz
  obtain ⟨x,hx,i,hi,rfl⟩ := mem_prod.mp hz
  have a := (d.through_level hi).1
  obtain ⟨p,hp,w⟩ := d.prefix_lock g a
  have v := w.projected (M := M) (d.ordinal.subset_of_mem a) j.2.1
  have y := e.image g hp
  have h : pair x i ∈ prod J (through i) := pair_mem_prod.mpr ⟨hx,mem_insert _ _⟩
  rw [realized,mem_sep]
  constructor
  · rintro ⟨_,q,hq,k⟩
    obtain ⟨b,hb,l,r⟩ := f.directed _ y _ hq
    obtain ⟨_,_,_,s⟩ := pos_iff.mp (f.cond _ hb)
    obtain ⟨u,hu,_⟩ := s.total _ (empty_space d.base.model A₀)
    exact (v _ ((below_iff.mp l).2.2 hu) _ h).mp (k _ ((below_iff.mp r).2.2 hu))
  intro r
  exact ⟨pair_mem_prod.mpr ⟨j.2.1 hx,hi⟩,_,y,fun _ k => (v _ k _ h).mpr r⟩

end Arena

end
end CanonicalContinuum.Coding
