import Literature.Numerals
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


def Link (D B N : Z) (f : Z → Z) (x y z : Z) :=
  ∃ F ∈ D, ∃ G ∈ D, ∃ H ∈ D, pair F x ∈ B ∧ pair G y ∈ B ∧ pair H z ∈ B ∧
    AE N fun i => f (pair (ev F i) (ev G i)) = ev H i

variable {f : Z → Z}

namespace OrdinalPower
variable (h : OrdinalPower D K N J B)
include h


theorem link_iff (p : pair F x ∈ B) (q : pair G y ∈ B) (r : pair H z ∈ B) :
    Link D B N f x y z ↔ AE N fun i => f (pair (ev F i) (ev G i)) = ev H i := by
  refine ⟨?_,fun e => ⟨_,(h.typed p).1,_,(h.typed q).1,_,(h.typed r).1,p,q,r,e⟩⟩
  rintro ⟨_,_,_,_,_,_,a,b,c,w⟩
  have u := h.base
  have eq := (((h.same p a).mp rfl).and u ((h.same q b).mp rfl)).and u ((h.same r c).mp rfl)
  exact (eq.and u w).mono u fun _ _ t => by rw [t.1.1.1,t.1.1.2,t.1.2]; exact t.2

theorem link_unique (p : Link D B N f x y z) (q : Link D B N f x y i) : z = i := by
  obtain ⟨_,_,_,_,_,_,a,b,c,r⟩ := p
  obtain ⟨H,_,d⟩ := h.onto _ (show i ∈ J by
    obtain ⟨_,_,_,_,_,_,_,_,e,_⟩ := q
    exact h.new e)
  exact (h.same c d).mpr ((r.and h.base ((h.link_iff a b d).mp q)).mono h.base
    fun _ _ e => e.1.symm.trans e.2)

theorem link_inj (m : BoxMap K f)
    (p : Link D B N f x y z) (q : Link D B N f a b z) : x = a ∧ y = b := by
  obtain ⟨F,_,G,_,H,_,r,s,t,u⟩ := p
  obtain ⟨F',r'⟩ : ∃ F', pair F' a ∈ B := by
    obtain ⟨L,_,_,_,_,_,e,_⟩ := q
    exact ⟨_,e⟩
  obtain ⟨G',s'⟩ : ∃ G', pair G' b ∈ B := by
    obtain ⟨L,_,_,_,_,_,_,e,_⟩ := q
    exact ⟨_,e⟩
  have eq := (u.and h.base ((h.link_iff r' s' t).mp q)).mono h.base
    (q := fun i => ev F i = ev F' i ∧ ev G i = ev G' i) fun i hi l =>
      pair_inj.mp (m.2.1 _ (pair_mem_prod.mpr
        ⟨value (h.typed r).2 hi,value (h.typed s).2 hi⟩)
        _ (pair_mem_prod.mpr ⟨value (h.typed r').2 hi,value (h.typed s').2 hi⟩)
        (l.1.trans l.2.symm))
  exact ⟨(h.same r r').mpr (eq.mono h.base fun _ _ l => l.1),
    (h.same s s').mpr (eq.mono h.base fun _ _ l => l.2)⟩

theorem link_exists (w : Fn D f) (m : BoxMap K f)
    (p : pair F x ∈ B) (q : pair G y ∈ B) :
    ∃ H ∈ D, ∃ z ∈ J, pair H z ∈ B ∧ Link D B N f x y z := by
  have a := (h.typed p).1
  have b := (h.typed q).1
  have s := h.zf
  let u := fun i => f (pair (ev F i) (ev G i))
  have g : Fn D u := by unfold u; model
  have k := graph_mem s (dom h.base) g
  have e := entry h.fn (name_iff.mpr ⟨k,graph_fn
    fun _ l => m.1 _ (pair_mem_prod.mpr ⟨value (h.typed p).2 l,value (h.typed q).2 l⟩)⟩)
  exact ⟨_,k,_,h.new e,e,(h.link_iff p q e).mpr (.of_all h.base fun _ a => by rw [ev_graph a])⟩

end OrdinalPower

end Propagation

end
end UniversalDet.Literature
