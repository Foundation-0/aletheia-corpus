import Continuum.Front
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

namespace Arena
variable (d : Arena M I R κ)
include d

theorem two_slices (b : Stage M I R κ C B) (h : H ∈ λ₀) (nl : ¬Limit.NoLast H)
    (ht : t ∈ F₀) (hu : u ∈ F₀) (a : Stage M I R κ D r) (v : Stage M I R κ D s)
    (l : r ⊆ branchAt I C B H t) (k : s ⊆ branchAt I C B H u)
    (eq : cut M I λ₀ (compatibleColumns I R C H t u) r =
      cut M I λ₀ (compatibleColumns I R C H t u) s) :
    ∃ E, Stage M I R κ (splice C H D) E ∧ Keeps C B H (splice C H D) E ∧
      branchAt I (splice C H D) E H t = r ∧ branchAt I (splice C H D) E H u = s := by
  have m := d.base.model
  have hm := m.trans _ d.levels h
  have hk := m.product d.toBoard.all.1 hm
  have j := (d.front_region b h ht hu).1
  have tail := d.branch b h ht
  have sub : D ⊆ C \ H := club_sub a.club.sub tail.club.sub a.split tail.split d.nonempty l
  have o : Overlap A₀ L₀ (prod I C) (prod I H) t u r s := by
    refine overlap_of_projection a.split (Board.column_lower j.2.2) eq ?_
    intro z hz n w
    obtain ⟨i,hi,β,hβ,rfl⟩ := mem_prod.mp hz
    have bt : β ∉ H := fun i => n (pair_mem_prod.mpr ⟨hi,i⟩)
    have hb := ((d.ordinal.mem hβ).notMem_iff_subset (d.ordinal.mem h)).mp bt
    refine pair_mem_prod.mpr ⟨mem_sep.mpr ⟨hi,?_⟩,hβ⟩
    intro q hq iq y hy yh
    exact w _ (mem_inter.mpr ⟨pair_mem_prod.mpr ⟨hq,hy⟩,pair_mem_prod.mpr ⟨hq,yh⟩⟩)
      (ordered.mpr ⟨q,hq,i,hi,y,b.club.sub hy,β,hβ,rfl,rfl,iq,hb yh⟩)
  obtain ⟨E,e,sub',r',s'⟩ := patch_two b.split a.split v.split hk
    (Board.time_lower (d.ordinal.mem h).isTransitive) ht hu l k o
  rw [prod_splice] at e
  have g := closed_splice d.ordinal h nl b.closed a.closed sub
  have cm := m.un (m.intersection b.club.mem hm) a.club.mem
  have same (x : Z) : branchAt I (splice C H D) E H x = branchAt I C E H x := by
    ext y
    rw [branchAt_iff,branchAt_iff,splice_prefix sub]
  exact ⟨E,⟨(Omega.closed_iff cm).mp g,e⟩,⟨sub',splice_prefix sub⟩,
    (same _).trans r',(same _).trans s'⟩

theorem one_slice (b : Stage M I R κ C B) (h : H ∈ λ₀) (nl : ¬Limit.NoLast H)
    (ht : t ∈ F₀) (l : relates S₀ r (branchAt I C B H t)) :
    ∃ D E, Stage M I R κ D E ∧ Keeps C B H D E ∧ branchAt I D E H t = r := by
  obtain ⟨a,_,u⟩ := below_iff.mp l
  obtain ⟨F,f,g⟩ := club_iff.mp a
  have y : Stage M I R κ F r := ⟨f,g⟩
  obtain ⟨E,e,k,w,_⟩ := d.two_slices b h nl ht ht y y u u rfl
  exact ⟨_,E,e,k,w⟩

theorem decide_one (b : Stage M I R κ C B) (h : H ∈ λ₀) (nl : ¬Limit.NoLast H)
    (ht : t ∈ F₀) (x T : Z) :
    ∃ D E, Stage M I R κ D E ∧ Keeps C B H D E ∧
      (pair x (branchAt I D E H t) ∈ T ∨ NoBit P₀ S₀ T x (branchAt I D E H t)) := by
  obtain ⟨r,l,y⟩ := dense_bit (d.forcing d.toBoard.all.1) (d.branch b h ht).cond x T
  obtain ⟨D,E,a,k,v⟩ := d.one_slice b h nl ht l
  exact ⟨D,E,a,k,by rw [v]; exact y⟩

end Arena

end
end CanonicalContinuum.Coding
