import Continuum.Columns
namespace CanonicalContinuum.Coding
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Matrix
noncomputable section
variable {M I R K C D B E F G J H U V X A L x y z t u i j a b c : Z}

variable {κ : UniversalDet.Ord} {p q r s T : Z}
local notation "λ₀" => κ.toZFSet
local notation "P₀" => poset M I R λ₀ I
local notation "S₀" => inclusion P₀

structure Arena (M I R : Z) (κ : UniversalDet.Ord)  : Prop extends Board M I R κ.toZFSet where
  zfc : ModelsZFC M
  big : Omega.Big M κ

theorem club_sub (h : D ⊆ K) (k : C ⊆ K)
    (r : Split M (prod I K) L (prod I D) B)
    (b : Split M (prod I K) L (prod I C) E)
    (n : I.Nonempty) (l : B ⊆ E) : D ⊆ C := by
  apply active_mono (fun _ u => u) n h
  rw [full_active h,full_active k]
  exact b.free_mono r l

theorem trivial_cut (b : Split M (prod I K) L U B) (n : ¬J.Nonempty) :
    cut M I K J B = space M (prod I K) := by
  ext x
  constructor
  · exact fun p => (mem_projectBody.mp p).1
  intro h
  obtain ⟨y,k,_⟩ := b.total x h
  refine mem_projectBody.mpr ⟨h,y,k,?_⟩
  intro i a
  obtain ⟨j,hj,_⟩ := mem_prod.mp a
  exact (n ⟨j,hj⟩).elim

theorem club_iff : B ∈ P₀ ↔
    ∃ C, Omega.Club M κ C ∧ Split M (prod I λ₀) (order I R λ₀) (prod I C) B := by
  rw [whole_iff]
  apply exists_congr
  intro C
  exact ⟨fun ⟨h,c,b⟩ => ⟨(Omega.closed_iff h).mp c,b⟩,
    fun ⟨c,b⟩ => ⟨c.mem,(Omega.closed_iff c.mem).mpr c,b⟩⟩

namespace Arena
variable (d : Arena M I R κ)
include d

theorem align (j : Region M I R J) (a : r ∈ P₀) (b : s ∈ P₀)
    (e : cut M I λ₀ J r = cut M I λ₀ J s) :
    ∃ C u v, Omega.Club M κ C ∧
      Split M (prod I λ₀) (order I R λ₀) (prod I C) u ∧
      Split M (prod I λ₀) (order I R λ₀) (prod I C) v ∧
      u ⊆ r ∧ v ⊆ s ∧ cut M I λ₀ J u = cut M I λ₀ J v := by
  obtain ⟨C,hc,f⟩ := club_iff.mp a
  obtain ⟨D,hd,g⟩ := club_iff.mp b
  have m := d.base.model
  by_cases n : J.Nonempty
  · unfold cut at e
    have w := f.project_split (m.product j.1 d.levels) (Board.column_lower j.2.2)
    have v := g.project_split (m.product j.1 d.levels) (Board.column_lower j.2.2)
    have l : C ⊆ D := active_mono j.2.1 n hc.sub (v.free_mono w (fun _ p => e ▸ p))
    have k : D ⊆ C := active_mono j.2.1 n hd.sub (w.free_mono v (fun _ p => e.symm ▸ p))
    have t : C = D := ZFSet.ext (fun _ => ⟨fun p => l p,fun p => k p⟩)
    subst D
    exact ⟨C,r,s,hc,f,g,fun _ i => i,fun _ i => i,e⟩
  have h := hc.inter hd d.zfc d.big
  have t := m.product d.toBoard.all.1 h.mem
  obtain ⟨u,hu,l⟩ := thin f t (prod_sub (fun _ i => i) (fun _ i => (mem_inter.mp i).1))
  obtain ⟨v,hv,k⟩ := thin g t (prod_sub (fun _ i => i) (fun _ i => (mem_inter.mp i).2))
  exact ⟨_,u,v,h,hu,hv,l,k,(trivial_cut hu n).trans (trivial_cut hv n).symm⟩

theorem assemble (j : Region M I R J) (h : Region M I R H) (a : p ∈ P₀) :
    Amalgamates S₀ (inclusion (poset M I R λ₀ J)) (inclusion (poset M I R λ₀ H))
      p (cut M I λ₀ J) (cut M I λ₀ H) (cut M I λ₀ (J ∩ H)) := by
  intro r s l k e
  obtain ⟨hr,_,u⟩ := below_iff.mp l
  obtain ⟨hs,_,v⟩ := below_iff.mp k
  have m := d.base.model
  obtain ⟨C,y,z,c,f,g,o,t,w⟩ := d.align (j.inter h m) hr hs e
  obtain ⟨D,_,b⟩ := club_iff.mp a
  have jm := m.product j.1 d.levels
  have hm := m.product h.1 d.levels
  have jl : Lower (order I R λ₀) (prod J λ₀) := Board.column_lower j.2.2
  have hl : Lower (order I R λ₀) (prod H λ₀) := Board.column_lower h.2.2
  have oy : y ⊆ p := fun _ r => u (o r)
  have tz : z ⊆ p := fun _ r => v (t r)
  have eq : projectBody M (prod I λ₀) (prod J λ₀ ∩ prod H λ₀) (cut M I λ₀ J y) =
      projectBody M (prod I λ₀) (prod J λ₀ ∩ prod H λ₀) (cut M I λ₀ H z) := by
    rw [← prod_meet]
    exact (cut_cut f.matrices (fun _ i => (mem_inter.mp i).1)).trans
      (w.trans (cut_cut g.matrices (fun _ i => (mem_inter.mp i).2)).symm)
  obtain ⟨B,i,sub,ej,eh⟩ := Matrix.amalgamate b (f.project_split jm jl) (g.project_split hm hl)
    jm hm jl hl (prod_sub j.2.1 (fun _ r => r)) (prod_sub h.2.1 (fun _ r => r))
    (m.product d.toBoard.all.1 c.mem) (b.free_mono f oy)
    (Split.restrict_mono oy _) (Split.restrict_mono tz _) eq
  have hb : B ∈ P₀ := club_iff.mpr ⟨C,c,i⟩
  exact ⟨B,below_iff.mpr ⟨hb,a,sub⟩,
    below_iff.mpr ⟨d.maps j hb,d.maps j hr,fun _ r => Split.restrict_mono o _ (ej ▸ r)⟩,
    below_iff.mpr ⟨d.maps h hb,d.maps h hs,fun _ r => Split.restrict_mono t _ (eh ▸ r)⟩⟩

end Arena

end
end CanonicalContinuum.Coding
