import Continuum.Quotient
namespace CanonicalContinuum.Rebuild
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix
noncomputable section
variable {M I R K J H G F T W B D X Y V E U A C p q r i j k x y z : Z}

variable {κ : UniversalDet.Ord}
local notation "K₀" => κ.toZFSet
local notation "P₀" => poset M I R K₀ I
local notation "S₀" => inclusion P₀
local notation "V₀" => extension M G
local notation "A₀" => space V₀ K₀
local notation "L₀" => lattice M I R
local notation "F₀" => space M (prod I K₀)

local notation "T₀" => membershipIndex M I R K₀ G
local notation "Φ" => fiber A₀ L₀ T₀
local notation "Flt" => AllFilters V₀ I R
local notation "Deg" => Degree M V₀ K₀
local notation "Rev" => RevOrder M V₀

/-- Only the comparison ground, the final model and the ordinal are
parameters. The compactness predicate ranges over families in V. -/
def Position (M V K p : Z) := Point V (Degree M V K) (RevOrder M V) p
def Precedes (M V p q : Z) := RevOrder M V q p
def display (M I R K G i : Z) :=
  fiber (space (extension M G) K) (lattice M I R) (membershipIndex M I R K G)
    (vertex (extension M G) I R i)

def AtVertex (L i W : Z) :=
  (∀ J ∈ W, J ∈ L) ∧ (∀ J ∈ L, J ∈ W ↔ i ∈ J)

theorem OrderData.atVertex (d : OrderData M I R) (hi : i ∈ I) :
    AtVertex (lattice M I R) i W ↔ W = vertex M I R i := by
  constructor
  · rintro ⟨s,e⟩
    ext J
    rw [vertex,d.principal_iff]
    constructor
    · intro p
      have j := d.lattice_iff.mp (s _ p)
      exact ⟨j,(d.section_le hi j).mpr ((e _ (s _ p)).mp p)⟩
    exact fun h => (e _ (d.lattice_iff.mpr h.1)).mpr ((d.section_le hi h.1).mp h.2)
  rintro rfl
  refine ⟨fun _ j => (d.principal_filter (d.section_mem hi)).2.1 j,?_⟩
  intro J j
  have h := d.lattice_iff.mp j
  rw [vertex,d.principal_iff,and_iff_right h,d.section_le hi h]

local notation "φ₀" => display M I R K₀ G

namespace Data
variable (d : Setting M I R κ) (g : Generic M (poset M I R κ.toZFSet I)
  (inclusion (poset M I R κ.toZFSet I)) G)
include d g

theorem display_iff : Position M V₀ K₀ p ↔ ∃ i ∈ I, p = φ₀ i := by
  have e := transport d g
  have a := order_data d g
  constructor
  · intro b
    obtain ⟨w,f,rfl⟩ := e.onto _ b.1.1
    obtain ⟨i,h,rfl⟩ := a.point_iff.mp ((e.point f).mp b)
    exact ⟨i,h,rfl⟩
  rintro ⟨i,h,rfl⟩
  have k := a.point_iff.mpr ⟨i,h,rfl⟩
  exact (e.point k.1.1).mpr k

theorem display_le (a : i ∈ I) (b : j ∈ I) :
    Precedes M V₀ (φ₀ i) (φ₀ j) ↔ relates R i j := by
  have v := order_data d g
  exact (on_fibers d g (v.principal_filter (v.section_mem b))
    (v.principal_filter (v.section_mem a))).trans (v.vertex_order a b)

theorem display_inj (a : i ∈ I) (b : j ∈ I) (h : φ₀ i = φ₀ j) : i = j := by
  have s := (display_le d g a a).mpr (d.base.reflexive a)
  apply d.antisymm
  · apply (display_le d g a b).mp
    rw [← h]; exact s
  apply (display_le d g b a).mp
  rw [← h]; exact s

theorem positions_mem : ∃ X ∈ V₀, ∀ p, p ∈ X ↔ Position M V₀ K₀ p := by
  have o := order_data d g
  have m := o.base.model
  let D := (filters V₀ I R).sep fun W => ∃ i ∈ I, AtVertex (lattice V₀ I R) i W
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ i ∈ v (some 0), AtVertex (v (some 1)) i (v none)) := by
    unfold AtVertex
    firstOrder
  have k : D ∈ V₀ := e.sep m o.filters_mem ![I,lattice V₀ I R] (by
    intro i; fin_cases i; exact o.all.1; exact o.lattice_mem)
  obtain ⟨X,x,r⟩ := (transport d g).images _ k (fun _ i => o.filters_iff.mp (mem_sep.mp i).1)
  refine ⟨X,x,?_⟩
  intro p
  rw [r,display_iff d g]
  constructor
  · rintro ⟨W,h,rfl⟩
    obtain ⟨_,i,a,t⟩ := mem_sep.mp h
    exact ⟨i,a,congrArg Φ ((o.atVertex a).mp t)⟩
  rintro ⟨i,h,rfl⟩
  exact ⟨_,mem_sep.mpr ⟨o.filters_iff.mpr (o.principal_filter (o.section_mem h)),
    i,h,(o.atVertex h).mpr rfl⟩,rfl⟩

theorem display_mem : graphOn I φ₀ ∈ V₀ := by
  have o := order_data d g
  have m := o.base.model
  have b := d.forcing d.toBoard.all.1
  have s := b.ground g
  obtain ⟨X,a,u⟩ := positions_mem d g
  let f := fun z => ∃ i ∈ I, ∃ p ∈ X, z = pair i p ∧
    ∃ W ∈ filters V₀ I R, AtVertex (lattice V₀ I R) i W ∧ IsFiber A₀ L₀ T₀ W p
  have eq : graphOn I φ₀ = (prod I X).sep f := by
    ext z
    constructor
    · intro k
      obtain ⟨i,hi,rfl⟩ := mem_graphOn.mp k
      have p := (u _).mpr ((display_iff d g).mpr ⟨i,hi,rfl⟩)
      exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hi,p⟩,_,hi,_,p,rfl,
        _,o.filters_iff.mpr (o.principal_filter (o.section_mem hi)),(o.atVertex hi).mpr rfl,
        isFiber_iff.mpr rfl⟩
    intro k
    obtain ⟨_,i,hi,p,_,rfl,W,_,w,t⟩ := mem_sep.mp k
    rw [(o.atVertex hi).mp w] at t
    exact pair_graphOn.mpr ⟨hi,isFiber_iff.mp t⟩
  have e : Expressible (fun _ (v : Option (Fin 7) → Z) =>
      ∃ i ∈ v (some 0), ∃ p ∈ v (some 1), v none = pair i p ∧
        ∃ W ∈ v (some 2), AtVertex (v (some 3)) i W ∧
          IsFiber (v (some 4)) (v (some 5)) (v (some 6)) W p) := by
    unfold AtVertex IsFiber
    firstOrder
  rw [eq]
  exact e.sep m (m.product o.all.1 a) ![I,X,filters V₀ I R,lattice V₀ I R,A₀,L₀,T₀] (by
    intro i; fin_cases i
    · exact o.all.1
    · exact a
    · exact o.filters_mem
    · exact o.lattice_mem
    · exact m.power _ (s d.levels)
    · exact s d.lattice_mem
    · exact index_mem d g)

end Data
end
end CanonicalContinuum.Rebuild
