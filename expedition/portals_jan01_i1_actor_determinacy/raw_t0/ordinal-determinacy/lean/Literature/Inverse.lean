import Literature.Link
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


theorem inverse (w : Fn D f) (p : BoxMap K f) :
    ∃ g, Fn D g ∧ (∀ y ∈ K, g y ∈ prod K K) ∧ ∀ x ∈ prod K K, g (f x) = x := by
  have m := h.zf
  have d := dom h.base
  have r := m.product d d
  obtain ⟨i,e⟩ := h.base.domain
  have u := m.trans _ d e
  let g (y : Z) := if ∃ z ∈ prod K K, f z = y then ⋃₀ ((prod K K).sep fun x => f x = y)
    else pair i i
  have l (x : Z) (b : x ∈ prod K K) : g (f x) = x := by
    unfold g
    rw [ite_eq_left (show ∃ z ∈ prod K K, f z = f x from ⟨_,b,rfl⟩)]
    exact singleton_union b fun y a => ⟨p.2.1 _ a _ b,by rintro rfl; rfl⟩
  refine ⟨g,by unfold g; model,?_,l⟩
  intro y _
  by_cases c : ∃ z ∈ prod K K, f z = y
  · obtain ⟨z,k,rfl⟩ := c
    rwa [l z k]
  simp only [g,c,ite_false]
  exact pair_mem_prod.mpr ⟨e,e⟩

theorem predecessor (w : Fn D f) (p : BoxMap K f)
    (e : pair T j ∈ B) (u : x ∈ j) (v : y ∈ j)
    (l : Link D B N f x y z) (r : i ∈ z) :
    ∃ a ∈ j, ∃ b ∈ j, Link D B N f a b i := by
  have m := h.zf
  have n := h.base
  have d := dom n
  obtain ⟨F,_,G,_,H,_,a,b,c,q⟩ := l
  obtain ⟨M,t,y'⟩ := h.onto _ (h.ordinal.mem_trans r (h.new c))
  obtain ⟨g,hg,k,s⟩ := h.inverse w p
  have o := (name_iff.mp t).1
  let A := graphOn K fun i => left (g (ev M i))
  let C := graphOn K fun i => right (g (ev M i))
  have lk (i : Z) (hi : i ∈ K) :
      left (g (ev M i)) ∈ K ∧ right (g (ev M i)) ∈ K := by
    obtain ⟨x,hx,y,hy,w⟩ := mem_prod.mp (k _ (value (name_iff.mp t).2 hi))
    rw [w,left_pair,right_pair]
    exact ⟨hx,hy⟩
  have l : Fn D left := by unfold left; model
  have rr : Fn D right := by unfold right; model
  have ha : A ∈ names D K :=
    name_iff.mpr ⟨graph_mem m d (by model),graph_fn fun _ h => (lk _ h).1⟩
  have hc : C ∈ names D K :=
    name_iff.mpr ⟨graph_mem m d (by model),graph_fn fun _ h => (lk _ h).2⟩
  have z' : AE N fun i => ev A i ∈ ev T i ∧ ev C i ∈ ev T i ∧
      f (pair (ev A i) (ev C i)) = ev M i := by
    refine ((((h.lt a e).mp u).and n ((h.lt b e).mp v)).and n
      (q.and n ((h.lt y' c).mp r))).mono n ?_
    rintro i hi ⟨⟨b,c⟩,d',l'⟩
    rw [← d'] at l'
    obtain ⟨Z',hz,j⟩ := p.2.2 _ (value (h.typed e).2 hi) _
      (pair_mem_prod.mpr ⟨b,c⟩) _ l'
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp hz
    have eq := s _ (pair_mem_prod.mpr ⟨value (h.typed e).2 hi |> h.ord.mem_trans hx,
      value (h.typed e).2 hi |> h.ord.mem_trans hy⟩)
    rw [j] at eq
    simp only [A,C,ev_graph hi,eq,left_pair,right_pair]
    exact ⟨hx,hy,j⟩
  have r₁ := entry h.fn ha
  have r₂ := entry h.fn hc
  exact ⟨_,(h.lt r₁ e).mpr (z'.mono n fun _ _ t => t.1),
    _,(h.lt r₂ e).mpr (z'.mono n fun _ _ t => t.2.1),
    (h.link_iff r₁ r₂ y').mpr (z'.mono n fun _ _ t => t.2.2)⟩

end OrdinalPower

end Propagation

end
end UniversalDet.Literature
