import Continuum.ClubImage
namespace CanonicalContinuum.Cone
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix
noncomputable section
variable {M I R X S K J H G F T W B D Y E U A C L V p q r i j k x y z a b : Z}
variable {f : Z → Z}
open Classical in
def column (x : Z) := if h : ∃ i, ∃ j, pair i j = x then h.choose else (∅ : Z)

theorem column_pair (i a : Z) : column (pair i a) = i := by
  have h : ∃ j, ∃ b, pair j b = pair i a := ⟨i,a,rfl⟩
  rw [column,dite_eq_left h]
  obtain ⟨j,hj⟩ := h.choose_spec
  exact (pair_inj.mp hj).1

def cellMap (f : Z → Z) (x : Z) := pair (column x) (f (second x))
theorem at_cell (f : Z → Z) (i a : Z) : cellMap f (pair i a) = pair i (f a) := by
  rw [cellMap,column_pair,second_pair]

namespace Listing
variable (d : Listing M K C f)
include d

theorem cell_mem (h : x ∈ prod I K) : cellMap f x ∈ prod I C := by
  obtain ⟨i,hi,j,hj,rfl⟩ := mem_prod.mp h
  rw [at_cell]
  exact pair_mem_prod.mpr ⟨hi,d.maps _ hj⟩

theorem cell_graph (w : I ∈ M) : graphOn (prod I K) (cellMap f) ∈ M := by
  let P := fun z => ∃ x ∈ prod I K, ∃ y ∈ prod I C, z = pair x y ∧
    ∃ i ∈ I, ∃ a ∈ K, ∃ b ∈ C, x = pair i a ∧ y = pair i b ∧ pair a b ∈ graphOn K f
  have eq : graphOn (prod I K) (cellMap f) = (prod (prod I K) (prod I C)).sep P := by
    ext z
    constructor
    · intro h
      obtain ⟨x,a,rfl⟩ := mem_graphOn.mp h
      have b := d.cell_mem a
      refine mem_sep.mpr ⟨pair_mem_prod.mpr ⟨a,b⟩,_,a,_,b,rfl,?_⟩
      obtain ⟨i,hi,j,hj,rfl⟩ := mem_prod.mp a
      exact ⟨_,hi,_,hj,_,d.maps _ hj,rfl,at_cell _ _ _,pair_graphOn.mpr ⟨hj,rfl⟩⟩
    intro h
    obtain ⟨_,_,a,_,_,rfl,i,_,j,_,k,_,rfl,rfl,e⟩ := mem_sep.mp h
    exact pair_graphOn.mpr ⟨a,by rw [at_cell,(pair_graphOn.mp e).2]⟩
  rw [eq]
  have e : Expressible (fun _ (v : Option (Fin 6) → Z) =>
    ∃ x ∈ v (some 0), ∃ y ∈ v (some 1), v none = pair x y ∧
      ∃ i ∈ v (some 2), ∃ a ∈ v (some 3), ∃ b ∈ v (some 4),
        x = pair i a ∧ y = pair i b ∧ pair a b ∈ v (some 5)) := by firstOrder
  have a := d.model.product w d.dom
  have b := d.model.product w d.cod
  exact e.sep d.model (d.model.product a b) ![prod I K,prod I C,I,K,C,graphOn K f] (by
    intro l; fin_cases l; exact a; exact b; exact w; exact d.dom; exact d.cod; exact d.graph)

theorem timing (b : Board M I R K) :
    Retime M (prod I K) (order I R K) (prod I C) (cellMap f) := by
  have a := b.base.order.conditions
  refine ⟨b.frame,d.model.product a d.cod,?_,d.cell_graph a,fun _ h => d.cell_mem h,?_,?_,?_⟩
  · intro x h
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_prod.mp h
    exact pair_mem_prod.mpr ⟨hi,d.club.1 _ hj⟩
  · intro x h
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_prod.mp h
    obtain ⟨k,w,rfl⟩ := d.onto _ hj
    exact ⟨_,pair_mem_prod.mpr ⟨hi,w⟩,(at_cell _ _ _).symm⟩
  · intro x h y k e
    obtain ⟨i,_,a,ha,rfl⟩ := mem_prod.mp h
    obtain ⟨j,_,c,hc,rfl⟩ := mem_prod.mp k
    rw [at_cell,at_cell,pair_inj] at e
    rw [e.1,d.inj ha hc e.2]
  intro x h y k
  obtain ⟨i,hi,a,ha,rfl⟩ := mem_prod.mp h
  obtain ⟨j,hj,c,hc,rfl⟩ := mem_prod.mp k
  rw [at_cell,at_cell]
  constructor
  · intro l
    have t := cell_lt l
    exact ordered.mpr ⟨_,hi,_,hj,_,ha,_,hc,rfl,rfl,t.1,(d.lt ha hc).mp t.2⟩
  intro l
  have t := cell_lt l
  exact ordered.mpr ⟨_,hi,_,hj,_,d.mem ha,_,d.mem hc,rfl,rfl,t.1,(d.lt ha hc).mpr t.2⟩

theorem cells (a : I ∈ M) (s : ImageOn M K C V T f) :
    ImageOn M (prod I K) (prod I C) (prod I V) (prod I T) (cellMap f) := by
  refine ⟨d.model.product a s.domain,?_,d.model.product a s.image,?_,?_⟩
  · intro z h
    obtain ⟨_,i,_,j,rfl⟩ := mem_prod.mp h
    exact pair_mem_prod.mpr ⟨i,s.sub j⟩
  · intro z h
    obtain ⟨_,i,_,j,rfl⟩ := mem_prod.mp h
    exact pair_mem_prod.mpr ⟨i,s.incl j⟩
  intro z h
  obtain ⟨_,_,_,j,rfl⟩ := mem_prod.mp h
  rw [at_cell,pair_mem_prod,pair_mem_prod,s.iff _ j]

end Listing
end
end CanonicalContinuum.Cone
