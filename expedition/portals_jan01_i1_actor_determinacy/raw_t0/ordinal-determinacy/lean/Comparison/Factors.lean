import Comparison.Axes

/-! The factor map sends a representative to its pullback. It
descends to the quotient, preserves and reflects membership, and
takes constants to constants. These are atomic assertions only. -/
namespace UniversalDet.TA
noncomputable section
open ZFSet Search.Code Search.Code.Small Measure
variable {D I C U V A B X Y H J L T M F f a b s d t i z : Z}

open Forcing Companion
variable {G K W R j k x y : Z}

namespace Square
variable {P Q E : Z}


inductive Atom | eq | mem
def holds : Atom → Z → Z → Prop
  | .eq, x, y => x = y
  | .mem, x, y => x ∈ y

def Value (a : Atom) (K L f g i : Z) := ∃ x ∈ K, pair i x ∈ f ∧
  ∃ y ∈ L, pair i y ∈ g ∧ holds a x y

def Sat (a : Atom) (U f g : Z) :=
  ∃ S ∈ U, ∀ i ∈ S, ∀ x, pair i x ∈ f → ∀ y, pair i y ∈ g → holds a x y

variable {a : Atom} {g : Z} {axis : Axis}

theorem value_iff (r : Rep D I K f) (s : Rep D I L g) (e : i ∈ I) :
    Value a K L f g i ↔ ∀ x, pair i x ∈ f → ∀ y, pair i y ∈ g → holds a x y := by
  constructor
  · rintro ⟨x,_,h,y,_,k,t⟩ x' h' y' k'
    rw [(r.fn.2 _ e).unique h' h,(s.fn.2 _ e).unique k' k]
    exact t
  · intro h
    obtain ⟨x,hx,u⟩ := (isFunc_iff.mp r.fn).2.2 _ e
    obtain ⟨y,hy,v⟩ := (isFunc_iff.mp s.fn).2.2 _ e
    exact ⟨_,hx,u,_,hy,v,h _ u _ v⟩

theorem truth (m : ModelsZF D) (hi : I ∈ D) (r : Rep D I K f) (s : Rep D I L g) (a : Atom) :
    I.sep (Value a K L f g) ∈ powers D I := by
  have p : Expressible (fun _ (v : Option (Fin 4) → Z) =>
    Value a (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v none)) := by
    cases a <;> unfold Value holds <;> firstOrder
  exact mem_powers.mpr ⟨p.sep m hi ![K,L,f,g] (by
    intro j; fin_cases j; exact r.bound; exact s.bound; exact r.graph; exact s.graph),sep_subset⟩

theorem sat_iff (m : ModelsZF D) (hi : I ∈ D) (u : IsMeasure D I U)
    (r : Rep D I K f) (s : Rep D I L g) (a : Atom) :
    Sat a U f g ↔ I.sep (Value a K L f g) ∈ U := by
  constructor
  · rintro ⟨S,h,p⟩
    apply u.upward _ h _ (truth m hi r s a)
    exact fun i t => mem_sep.mpr ⟨(u.parts h).2 t,(value_iff r s ((u.parts h).2 t)).mpr (p i t)⟩
  exact fun h => ⟨_,h,fun _ t => (value_iff r s (mem_sep.mp t).1).mp (mem_sep.mp t).2⟩

theorem value_pull (r : Rep D I K f) (s : Rep D I L g) (axis : Axis) (a : Atom) :
    (prod I I).sep (Value a K L (pull I K f axis) (pull I L g axis)) =
      rect axis I (I.sep (Value a K L f g)) := by
  ext p
  by_cases h : p ∈ prod I I
  · obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp h
    rw [mem_sep,and_iff_right h,rect_iff axis hx hy,mem_sep,and_iff_right (coord_mem axis hx hy)]
    simp only [Value,pull_at r axis hx hy,pull_at s axis hx hy]
  · apply iff_of_false (fun u => h (mem_sep.mp u).1)
    intro e
    apply h
    cases axis with
    | fst =>
      obtain ⟨_,a,_,b,rfl⟩ := mem_prod.mp e
      exact pair_mem_prod.mpr ⟨(mem_sep.mp a).1,b⟩
    | snd =>
      obtain ⟨_,a,_,b,rfl⟩ := mem_prod.mp e
      exact pair_mem_prod.mpr ⟨a,(mem_sep.mp b).1⟩

structure Factor (D I P U : Z) (axis : Axis) : Prop where
  projection : Projects D I P U axis
  map : ∀ K f, Rep D I K f → Rep D (prod I I) K (pull I K f axis)
  atomic : ∀ K f L g, Rep D I K f → Rep D I L g → ∀ a,
    Sat a P (pull I K f axis) (pull I L g axis) ↔ Sat a U f g
  triangle : ∀ K f x, Rep D I K f → ConstantClass U f x → ConstantClass P (pull I K f axis) x

theorem factor (m : ModelsZF D) (hi : I ∈ D) (u : IsMeasure D I U) (q : IsMeasure D (prod I I) P)
    (p : Projects D I P U axis) : Factor D I P U axis := by
  refine ⟨p,fun _ _ r => pull_rep m hi r _,?_,?_⟩
  · intro K f L g r s a
    rw [sat_iff m (m.product hi hi) q (pull_rep m hi r _) (pull_rep m hi s _),
      value_pull r s,p _ (truth m hi r s a),sat_iff m hi u r s]
  · rintro K f z r ⟨S,h,k⟩
    have t := (p _ (u.onAlgebra h)).mpr h
    refine ⟨_,t,?_⟩
    intro i e
    obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp ((q.parts t).2 e)
    exact (pull_at r _ hx hy).mpr (k _ ((rect_iff _ hx hy).mp e))
end Square

end
end UniversalDet.TA
