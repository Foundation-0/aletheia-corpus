import Literature.Inverse
namespace UniversalDet.Literature
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure TA Boundary Forcing Integration
variable {D K A B C I J L U V F G H X Y R P Q x y z a b i j s t : Z}
set_option maxHeartbeats 1100000
open Classical
variable {W M N : Z}
namespace Propagation
variable {S T E H' U' V' L' : Z}


open Search.Code.Foundation

variable {f : Z → Z}

namespace OrdinalPower
variable (h : OrdinalPower D K N J B)
include h


theorem bounded (w : Fn D f) (p : BoxMap K f) (card : Initial D L)
    (a : L ∈ J) (u : x ∈ L) (v : y ∈ L) (l : Link D B N f x y z) :
    z ∈ L := by
  have m := h.zf
  have hl := m.trans _ h.height a
  have o := h.ordinal.mem a
  have oz := h.ordinal.mem (show z ∈ J by
    obtain ⟨_,_,_,_,_,_,_,_,q,_⟩ := l
    exact h.new q)
  by_contra bad
  have sub := (oz.notMem_iff_subset o).mp bad
  have b := level_mem o (pair_mem_prod.mpr ⟨u,v⟩)
  obtain ⟨j,hj,r,t⟩ := boxes_initial m hl o card _ b
  obtain ⟨T,_,e⟩ := h.onto _ (h.ordinal.mem_trans hj a)
  have pair' := below_box o (pair_mem_prod.mpr ⟨u,v⟩) hj r (mem_irrefl _)
  have ij := pair_mem_prod.mp pair'
  let g := fun i => ⋃₀ ((prod j j).sep fun z => Link D B N f (left z) (right z) i)
  have r' := m.trans _ hl hj
  have j' := m.product r' r'
  have d := h.graph
  have n := h.base.internal
  have lr : Fn D left := by unfold left; model
  have rr : Fn D right := by unfold right; model
  have c : Fn D g := by unfold g Link; model
  have spec (i : Z) (d : i ∈ L) : g i ∈ prod j j ∧ Link D B N f (left (g i)) (right (g i)) i := by
    obtain ⟨s,hs,q,hq,k⟩ := h.predecessor w p e ij.1 ij.2 l (sub d)
    have eq : g i = pair s q := by
      apply singleton_union (pair_mem_prod.mpr ⟨hs,hq⟩)
      intro x a
      obtain ⟨y,_,z,_,rfl⟩ := mem_prod.mp a
      simp only [left_pair,right_pair,pair_inj]
      exact ⟨fun t => h.link_inj p t k,by rintro ⟨rfl,rfl⟩; exact k⟩
    rw [eq,left_pair,right_pair]
    exact ⟨pair_mem_prod.mpr ⟨hs,hq⟩,k⟩
  apply t
  apply emb_of_fn m hl c (fun _ e => (spec _ e).1)
  intro i b j d e
  have y := (spec i b).2
  rw [e] at y
  exact h.link_unique y (spec _ d).2

def Closed (D L N B : Z) :=
  ∀ A ∈ powers D L, ∃ C ∈ D, CodesSet D L N B A C

theorem binary (k : Initial D K) (l : Initial D L) (a : L ∈ J)
    (p : Closed D L N B) :
    ∀ E ∈ powers D (prod L L), ∃ R ∈ D, CodesPair D L N B E R := by
  have m := h.zf
  have n := dom h.base
  obtain ⟨f,w,t⟩ := box_map m n h.ord (boxes_initial m n h.ord k)
  have u := m.trans _ h.height a
  have b := h.graph
  have o := h.base.internal
  have left' : Fn D left := by unfold left; model
  have right' : Fn D right := by unfold right; model
  intro E e
  have d := (mem_powers.mp e).1
  let A := L.sep fun z => ∃ x ∈ L, ∃ y ∈ L, pair x y ∈ E ∧ Link D B N f x y z
  have old : A ∈ powers D L :=
    mem_powers.mpr ⟨Rel.sep m u (by unfold Link; model),sep_subset⟩
  obtain ⟨C,hc,s⟩ := p _ old
  let X := prod K K
  let R := (prod X X).sep fun z =>
    pair (left (left z)) (f (pair (right (left z)) (right (right z)))) ∈ C
  have j := m.product n n
  have r : R ∈ D := by
    apply Rel.sep m (m.product j j)
    model
  refine ⟨R,r,?_⟩
  intro x hx F hf hF y hy G hg hG
  obtain ⟨H,hH,z,_,q,v⟩ := h.link_exists w t hF hG
  have hz := h.bounded w t l a hx hy v
  have eq : pair x y ∈ E ↔ z ∈ A := by
    refine ⟨fun e => mem_sep.mpr ⟨hz,x,hx,y,hy,e,v⟩,?_⟩
    intro i
    obtain ⟨_,i,_,j,_,b',p'⟩ := mem_sep.mp i
    obtain ⟨rfl,rfl⟩ := h.link_inj t p' v
    exact b'
  rw [eq,s _ hz _ hH q]
  refine AE.by_agreement h.base (((h.link_iff hF hG q).mp v).mono h.base ?_)
  intro i hi b'
  have e₁ : node F i ∈ X := pair_mem_prod.mpr ⟨hi,value (h.typed hF).2 hi⟩
  have e₂ : node G i ∈ X := pair_mem_prod.mpr ⟨hi,value (h.typed hG).2 hi⟩
  unfold R
  rw [mem_sep,and_iff_right (pair_mem_prod.mpr ⟨e₁,e₂⟩)]
  simp only [node,left_pair,right_pair,b']

end OrdinalPower

end Propagation

end
end UniversalDet.Literature
