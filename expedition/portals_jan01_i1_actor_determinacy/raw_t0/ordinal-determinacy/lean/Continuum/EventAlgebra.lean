import Continuum.Events
namespace CanonicalContinuum.Intermediate
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}
local notation "X₀" => events M P R
local notation "L₀" => space M X₀

def HasCol (P T i A : Z) := ∀ p ∈ P, p ∈ A ↔ pair i p ∈ T
def HasOpp (P R D A : Z) := ∀ p ∈ P, p ∈ A ↔ ¬ ∃ q ∈ D, pair q p ∈ R
def HasUnion (P F A : Z) := ∀ p ∈ P, p ∈ A ↔ ∃ D ∈ F, p ∈ D

def Build (P R K T L B A : Z) :=
  (∃ i ∈ K, HasCol P T i A) ∨ (∃ D ∈ B, HasOpp P R D A) ∨
    ∃ F ∈ L, (∀ D ∈ F, D ∈ B) ∧ HasUnion P F A

def growth (M P R K T : Z) :=
  filterPairs (prod (space M (events M P R)) (events M P R))
    (Build P R K T (space M (events M P R)))

theorem hasCol_iff (s' : A ⊆ P) : HasCol P T i A ↔ A = col P T i :=
  ⟨fun w => restrict_ext s' w,fun e _ a' => e.symm ▸ (mem_sep.trans (and_iff_right a'))⟩
theorem hasOpp_iff (s' : A ⊆ P) : HasOpp P R D A ↔ A = opp P R D :=
  ⟨fun w => restrict_ext s' w,fun e _ a' => e.symm ▸ (mem_sep.trans (and_iff_right a'))⟩
theorem hasUnion_iff (s' : A ⊆ P) (v : ⋃₀ F ⊆ P) : HasUnion P F A ↔ A = ⋃₀ F := by
  refine ⟨fun w => ?_,?_⟩
  · ext p
    exact ⟨fun h => mem_sUnion.mpr ((w _ (s' h)).mp h),
      fun h => (w _ (v h)).mpr (mem_sUnion.mp h)⟩
  rintro rfl p _
  exact mem_sUnion

open BaseFacts
theorem growth_mem (o : Base M P R) (k' : K ∈ M) (v : T ∈ M) : growth M P R K T ∈ M := by
  have m := o.model
  have d := event_mem o
  have l := m.power _ d
  have w : InModel M ![P,R,K,T,L₀] := by
    intro i; fin_cases i
    · exact o.order.conditions
    · exact o.order.order
    · exact k'
    · exact v
    · exact l
  have e : Expressible (fun _ (u : Option (Option (Option (Fin 5))) → Z) =>
      Build (u (some (some (some 0)))) (u (some (some (some 1))))
        (u (some (some (some 2)))) (u (some (some (some 3)))) (u (some (some (some 4))))
        (u (some none)) (u none)) := by
    unfold Build HasCol HasOpp HasUnion; firstOrder
  obtain ⟨φ,h⟩ := e
  have y' := m.product l d
  apply m.filter y' _ _ w φ
  intro x hx y hy z hz
  exact h _ m.trans (fun _ => False) _ (((w.cons (m.trans _ y' hz)).cons hx).cons hy)

structure Algebra (M P R K T U : Z) : Prop where
  base : Base M P R
  index : K ∈ M
  table : T ∈ M
  down : Down K R T
  generated : Generated M (events M P R) (growth M P R K T) U

theorem exists_algebra (o : Base M P R) (k' : K ∈ M) (v : T ∈ M) (d : Down K R T) :
    ∃ U, Algebra M P R K T U := by
  obtain ⟨U,a'⟩ := generate o.model (event_mem o) (growth_mem o k' v)
  exact ⟨U,o,k',v,d,a'⟩

namespace Algebra
variable (d : Algebra M P R K T U)
include d
theorem sub : U ⊆ X₀ := d.generated.sub
theorem member : U ∈ M := d.generated.member

theorem close (v : A ∈ X₀) (l : Build P R K T L₀ U A) : A ∈ U :=
  d.generated.closed _ v (pair_filterPairs.mpr ⟨pair_mem_prod.mpr
    ⟨in_space.mpr ⟨d.sub,d.member⟩,v⟩,l⟩)

theorem columns (h : i ∈ K) : col P T i ∈ U := by
  have v := col_mem d.base d.index d.table d.down h
  exact d.close v (.inl ⟨_,h,(hasCol_iff (in_events.mp v).1.1).mpr rfl⟩)

theorem opposite (h : A ∈ U) : opp P R A ∈ U := by
  have v := opp_mem d.base (in_events.mp (d.sub h)).1.2
  exact d.close v (.inr (.inl ⟨_,h,(hasOpp_iff (in_events.mp v).1.1).mpr rfl⟩))

theorem unions (h : F ∈ M) (l : F ⊆ U) : ⋃₀ F ∈ U := by
  have j : F ∈ L₀ := in_space.mpr ⟨fun _ i => d.sub (l i),h⟩
  have v := union_mem d.base j
  have t' := (in_events.mp v).1.1
  exact d.close v (.inr (.inr ⟨_,j,fun _ i => l i,(hasUnion_iff t' t').mpr rfl⟩))
end Algebra
end
end CanonicalContinuum.Intermediate
