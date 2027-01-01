import Continuum.Align
namespace CanonicalContinuum.Cone
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix
noncomputable section
variable {M I R X S K J H G F T W B D Y E U A C L V p q r i j k x y z a b : Z}
variable {f : Z → Z}

/-- An order isomorphism of a frame onto the free cells of a body. -/
structure Retime (M A L U : Z) (f : Z → Z) : Prop where
  frame : Frame M A L
  free : U ∈ M
  sub : U ⊆ A
  graph : graphOn A f ∈ M
  maps : ∀ i ∈ A, f i ∈ U
  onto : ∀ j ∈ U, ∃ i ∈ A, j = f i
  one : ∀ i ∈ A, ∀ j ∈ A, f i = f j → i = j
  order : ∀ i ∈ A, ∀ j ∈ A, relates L (f i) (f j) ↔ relates L i j

def Records (A U F x y : Z) :=
  ∀ i ∈ A, ∀ j ∈ U, pair i j ∈ F → (i ∈ x ↔ j ∈ y)

def sample (A U F y : Z) := A.sep fun i => ∃ j ∈ U, pair i j ∈ F ∧ j ∈ y
def spread (A U F x : Z) := U.sep fun j => ∃ i ∈ A, pair i j ∈ F ∧ i ∈ x

namespace Retime
variable (t : Retime M A L U f)
include t
local notation "ℱ" => graphOn A f

theorem test : Records A U ℱ x y ↔ ∀ i ∈ A, i ∈ x ↔ f i ∈ y := by
  refine ⟨fun h _ a => h _ a _ (t.maps _ a) (pair_graphOn.mpr ⟨a,rfl⟩),?_⟩
  intro h i a j _ w
  rw [(pair_graphOn.mp w).2]
  exact h _ a

theorem extract (h : y ∈ space M A) :
    ∃ x ∈ space M A, Records A U ℱ x y := by
  have m := t.frame.model
  have e : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ j ∈ v (some 0), pair (v none) j ∈ v (some 1) ∧ j ∈ v (some 2)) := by firstOrder
  have a : sample A U ℱ y ∈ M := e.sep m t.frame.cells ![U,ℱ,y] (by
    intro l; fin_cases l; exact t.free; exact t.graph; exact (in_space.mp h).2)
  refine ⟨_,in_space.mpr ⟨sep_subset,a⟩,t.test.mpr ?_⟩
  intro i hi
  rw [mem_sep,and_iff_right hi]
  exact ⟨fun ⟨_,_,p,w⟩ => (pair_graphOn.mp p).2 ▸ w,
    fun k => ⟨_,t.maps _ hi,pair_graphOn.mpr ⟨hi,rfl⟩,k⟩⟩

theorem plant (h : x ∈ space M A) :
    ∃ y ∈ space M A, Records A U ℱ x y ∧ y ⊆ U := by
  have m := t.frame.model
  have e : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ i ∈ v (some 0), pair i (v none) ∈ v (some 1) ∧ i ∈ v (some 2)) := by firstOrder
  have a : spread A U ℱ x ∈ M := e.sep m t.free ![A,ℱ,x] (by
    intro l; fin_cases l; exact t.frame.cells; exact t.graph; exact (in_space.mp h).2)
  refine ⟨_,in_space.mpr ⟨fun _ k => t.sub (mem_sep.mp k).1,a⟩,t.test.mpr ?_,sep_subset⟩
  intro i hi
  rw [mem_sep,and_iff_right (t.maps _ hi)]
  refine ⟨fun k => ⟨_,hi,pair_graphOn.mpr ⟨hi,rfl⟩,k⟩,?_⟩
  rintro ⟨j,hj,p,v⟩
  exact (t.one _ hi _ hj (pair_graphOn.mp p).2).symm ▸ v

theorem extend (b : Split M A L U B) (h : x ∈ space M A) :
    ∃ y ∈ B, Records A U ℱ x y := by
  obtain ⟨z,k,a,_⟩ := t.plant h
  obtain ⟨y,c,v⟩ := b.total _ k
  exact ⟨_,c,t.test.mpr fun _ i => ((t.test.mp a) _ i).trans (v _ (t.maps _ i))⟩

theorem ext_left (u : x ∈ space M A) (v : z ∈ space M A)
    (a : Records A U ℱ x y) (b : Records A U ℱ z y) : x = z := by
  ext i
  by_cases h : i ∈ A
  · exact ((t.test.mp a) _ h).trans ((t.test.mp b) _ h).symm
  exact iff_of_false (fun r => h ((in_space.mp u).1 r)) (fun r => h ((in_space.mp v).1 r))

theorem ext_right (c : Split M A L U B) (u : y ∈ B) (v : z ∈ B)
    (a : Records A U ℱ x y) (b : Records A U ℱ x z) : y = z := by
  apply c.unique u v
  intro j hj
  obtain ⟨i,h,rfl⟩ := t.onto _ hj
  exact ((t.test.mp a) _ h).symm.trans ((t.test.mp b) _ h)

end Retime
end
end CanonicalContinuum.Cone
