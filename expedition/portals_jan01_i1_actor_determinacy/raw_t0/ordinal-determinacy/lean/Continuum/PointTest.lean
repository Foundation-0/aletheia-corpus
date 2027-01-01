import Continuum.PresentOrder
namespace CanonicalContinuum.Definition
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Rebuild
noncomputable section
variable {M V B C A X Y K G P R I x y z t p q : Z}
variable {α β : Type} {T : Z → Prop} {Q : Env α → Prop}
variable {D E L F U H J : Z} {κ : UniversalDet.Ord}
local notation "K₁" => κ.toZFSet
local notation "V₁" => extension M G
local notation "P₁" => poset M I R K₁ I
local notation "S₁" => inclusion P₁
variable {U₀ : Z → Prop} {le : Z → Z → Prop} {r : Z}


def CompactTest (D E L p : Z) :=
  p ∈ D ∧ ∀ X ∈ L, DirectedTest E X → ∀ z ∈ D, JoinTest D E X z →
    relates E p z → ∃ i ∈ X, relates E p i

def PointTest (C E p : Z) :=
  p ∈ C ∧ ∃ q ∈ C, relates E p q ∧ ¬ relates E q p ∧
    ∀ r ∈ C, relates E p r → ¬ relates E r p → relates E q r

namespace Presents
variable (a : Presents U₀ le D E)
include a

theorem compact : CompactTest D E (space V D) p ↔ Compact V U₀ le p := by
  constructor
  · rintro ⟨h,l⟩
    refine ⟨(a.points _).mp h,?_⟩
    intro X x b z j k
    have s : X ⊆ D := fun i i' => (a.points i).mpr (b.points _ i')
    have t := (a.points _).mpr j.point
    obtain ⟨i,r,e⟩ := l _ (in_space.mpr ⟨s,x⟩) ((a.directed s).mpr b) _ t
      ((a.join s t).mpr j) ((a.order _ h _ t).mpr k)
    exact ⟨i,r,(a.order _ h _ (s r)).mp e⟩
  rintro ⟨h,l⟩
  have u := (a.points _).mpr h
  refine ⟨u,?_⟩
  intro X x b z t j k
  obtain ⟨s,w⟩ := in_space.mp x
  obtain ⟨i,r,e⟩ := l _ w ((a.directed s).mp b) _ ((a.join s t).mp j)
    ((a.order _ u _ t).mp k)
  exact ⟨i,r,(a.order _ u _ (s r)).mpr e⟩

theorem compacts (m : ModelsZF V) (d : Def V T D) (e : Def V T E) :
    ∃ C, Def V T C ∧ Presents (Compact V U₀ le) le C E := by
  let F := D.sep (Compact V U₀ le)
  have b (p) : p ∈ F ↔ Compact V U₀ le p := by
    rw [show F = D.sep (Compact V U₀ le) from rfl,mem_sep]
    exact ⟨And.right,fun w => ⟨(a.points _).mpr w.1,w⟩⟩
  have s : F ⊆ D := fun _ i => (mem_sep.mp i).1
  refine ⟨F,?_,b,fun _ i _ j => a.order _ (s i) _ (s j)⟩
  have l : Expressible (fun _ (v : Env (Option (Fin 3))) =>
      CompactTest (v (some 0)) (v (some 1)) (v (some 2)) (v none)) := by
    unfold CompactTest DirectedTest JoinTest relates
    firstOrder
  apply Def.subsets m d s l ![D,E,space V D] (by
    intro i; fin_cases i; exact d; exact e; exact d.power m)
  exact fun _ _ => a.compact.trans (b _).symm

end Presents

theorem point_iff {U : Z → Prop} (b : Presents (Compact V U le) le C E) :
    PointTest C E p ↔ Point V U le p := by
  constructor
  · rintro ⟨i,q,j,h,k,w⟩
    refine ⟨(b.points _).mp i,q,(b.points _).mp j,(b.order _ i _ j).mp h,
      fun t => k ((b.order _ j _ i).mpr t),?_⟩
    intro r s u v
    have l := (b.points _).mpr s
    exact (b.order _ j _ l).mp (w _ l ((b.order _ i _ l).mpr u)
      (fun t => v ((b.order _ l _ i).mp t)))
  rintro ⟨i,q,j,h,k,w⟩
  have a := (b.points _).mpr i
  have c := (b.points _).mpr j
  refine ⟨a,q,c,(b.order _ a _ c).mpr h,fun t => k ((b.order _ c _ a).mp t),?_⟩
  intro r l u v
  exact (b.order _ c _ l).mpr (w _ ((b.points _).mp l) ((b.order _ a _ l).mp u)
    (fun t => v ((b.order _ l _ a).mpr t)))
end
end CanonicalContinuum.Definition
