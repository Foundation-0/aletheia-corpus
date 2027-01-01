import Continuum.ThreeQueries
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

variable {N : Z}
local notation "g₀" => realized I λ₀ G
local notation "x₀" => readBits λ₀ G T
local notation "z₀" => classes M I λ₀ W g₀


open CanonicalContinuum.Definition
local notation "V₁" => extension M G

namespace Arena
variable (d : Arena M I R κ)
include d
theorem select_certificate (g : Generic M P₀ S₀ G) (b : Stage M I R κ C B) (a : B ∈ G)
    (v : Down λ₀ S₀ T) (t' : T ∈ M) (r : Reads M I R λ₀ T W C B)
    (k : W = support M I R λ₀ λ₀ T B) : Direct M selectBits z₀ x₀ := by
  have eq : x₀ = (λ₀).sep (ReadYes (space M λ₀) C F₀ z₀ P₀ B I T) := by
    ext i
    rw [mem_sep]
    constructor
    · intro y
      have h := (mem_sep.mp y).1
      obtain ⟨t,j,u,q⟩ := (d.recover_bit g b a v r k h).mp y
      have l := (d.through_level h).1
      have e := d.assignment l j
      exact ⟨h,_,d.early_mem b l,early_iff.mpr rfl,t,e,u,_,
        (d.branch b l e).cond,isBranch_iff.mpr rfl,q⟩
    rintro ⟨h,L,_,w,t,_,u,p,_,f,q⟩
    rw [early_iff.mp w] at f
    rw [isBranch_iff.mp f] at q
    exact (d.recover_bit g b a v r k h).mpr ⟨t,((classes_iff d.ordinal).mp u).2.1,u,q⟩
  refine ⟨_,d.levels,![space M λ₀,C,F₀,P₀,B,I,T],?_,eq⟩
  intro i; fin_cases i
  · exact d.base.model.power _ d.levels
  · exact b.club.mem
  · exact d.frame.matrices
  · exact d.poset_mem d.toBoard.all.1
  · exact b.split.body
  · exact d.toBoard.all.1
  · exact t'

theorem forget_certificate (g : Generic M P₀ S₀ G) (v : FilterCode M I R W) (w : W ∈ M)
    (a : FilterCode M I R X) (s : X ⊆ W) :
    Direct M forgetClass (classes M I λ₀ X g₀) z₀ := by
  let Z' := classes M I λ₀ X g₀
  have eq : (tags M I λ₀).sep (Coarse λ₀ F₀ W Z') = z₀ := by
    refine classes_eq d.ordinal sep_subset ?_
    intro i hi t ht
    have h := (d.through_level hi).1
    have e : λ₀ ∩ through i = through i := ZFSet.ext fun _ =>
      ⟨fun k => (mem_inter.mp k).2,fun k => mem_inter.mpr ⟨d.ordinal.subset_of_mem h k,k⟩⟩
    rw [mem_sep,and_iff_right ((tags_iff d.ordinal).mpr ⟨hi,ht⟩)]
    constructor
    · rintro ⟨_,_,_,_,q,u,_,l,H,_,r,p⟩
      obtain ⟨rfl,rfl⟩ := pair_inj.mp q
      rw [early_iff.mp r,e] at p
      exact d.matches_trans v p (Matches.weaken s ((classes_iff d.ordinal).mp l).2.2)
    intro q
    have k := d.segment_ground g h
    have l := a.agrees (segment_agrees I (through i) g₀)
    exact ⟨_,hi,_,d.assignment h ht,rfl,_,d.assignment h k,(classes_iff d.ordinal).mpr ⟨hi,k,l⟩,
      _,h,early_iff.mpr e.symm,d.matches_trans v q (Matches.weaken s l.symm)⟩
  refine ⟨_,d.tags_mem,![λ₀,F₀,W],?_,eq.symm⟩
  intro j; fin_cases j; exact d.levels; exact d.frame.matrices; exact w

theorem expand_certificate (g : Generic M P₀ S₀ G) (b : Stage M I R κ C B) (a : B ∈ G)
    (v : Down λ₀ S₀ T) (k : T ∈ M) (r : Reads M I R λ₀ T W C B) (f : FilterCode M I R W)
    (w : W ∈ M) : Direct M expandClass x₀ z₀ := by
  have eq : (tags M I λ₀).sep (ReadClass λ₀ F₀ (space M λ₀) C I P₀ S₀ B T W x₀) = z₀ := by
    refine classes_eq d.ordinal sep_subset ?_
    intro i hi t ht
    rw [mem_sep,and_iff_right ((tags_iff d.ordinal).mpr ⟨hi,ht⟩)]
    exact d.decode_row g b a v r f hi ht
  have o := d.forcing d.toBoard.all.1
  refine ⟨_,d.tags_mem,![λ₀,F₀,space M λ₀,C,I,P₀,S₀,B,T,W],?_,eq.symm⟩
  intro j; fin_cases j
  · exact d.levels
  · exact d.frame.matrices
  · exact d.base.model.power _ d.levels
  · exact b.club.mem
  · exact d.toBoard.all.1
  · exact o.order.conditions
  · exact o.order.order
  · exact b.split.body
  · exact k
  · exact w
end Arena

theorem Setting.by_three (d : Setting M I R κ) (g : Generic M P₀ S₀ G)
    (s : x ⊆ λ₀) (v : x ∈ V₁) (t' : y ⊆ λ₀) (w : y ∈ V₁) :
    Below M V₁ x y ↔ Three M V₁ x y := by
  refine ⟨fun l => ?_,Three.below⟩
  have q := (d.degree_test g s v t' w).mp l
  obtain ⟨T,t,r,rfl,W,m,f,h,D,E,a,b,u,k,_⟩ := d.read_generic g s v
  obtain ⟨T',t₁,r₁,rfl,X,n,j,p,D',E',a₁,b₁,u₁,_⟩ := d.read_generic g t' w
  have sub : X ⊆ W := by
    intro J z
    have i := d.lattice_iff.mp (j.1 z)
    exact (h _ i).mp (q _ i ((p _ i).mpr z))
  have i := d.expand_certificate g b₁ a₁ r₁ t₁ u₁ j n
  have o := d.forget_certificate g f m j sub
  have c := d.forcing d.toBoard.all.1
  have l₁ := i.generates expand_bounded _ (c.zf g) (c.ground g) w
  have l₂ := o.generates forget_bounded _ (c.zf g) (c.ground g) l₁
  exact ⟨_,l₁,_,l₂,i,o,d.select_certificate g b a r t u k⟩
end
end CanonicalContinuum.Coding
