import Foundations.DoubleQuotient

/-! Lift any table of potential quotient requests to a dense open
set in the ground. On a generic exhibiting density, failure is excluded. -/
namespace UniversalDet.Foundations.Double
noncomputable section
open ZFSet Search.Code Search.Code.Small Successor Forcing Iteration Order Preserve
variable {M X Y U V A B C D E I F H S T a b c x y p q r g : Z} {κ δ : Ord} {ι : Type}
open Cross
variable {η ζ α β : Ord} {j : Z → Z}
variable {K W L R J G Z' z f h i : Z}
open Tower
variable {P Q N n o t : Z}
open Search.Code.Collapse Limit.Packing
variable {γ μ : Ord}
open Fusion
variable {τ σ ν u v : Z}

def Answer (P R Q T U r : Z) :=
  ∃ t ∈ P, ∃ x ∈ Q, pair t x ∈ U ∧ relates R r t ∧ pair x r ∈ T

def answers (M : Z) (κ : Ord) (U : Z) :=
  (nodes M κ).sep (Answer (nodes M κ) (steps M κ) (levy κ) (table M κ) U)

def lift (M : Z) (κ : Ord) (U : Z) :=
  (nodes M κ).sep fun r => r ∈ answers M κ U ∨ ¬ ∃ s ∈ answers M κ U, relates (steps M κ) s r

def Names (P U H D : Z) := ∀ t ∈ P, t ∈ D ↔ ∃ x ∈ H, pair t x ∈ U

abbrev residualOpens (M : Z) (κ : Ord) (H : Z) :=
  openSets (extension M H) (quotient M κ H) (relation M κ H)

namespace Ground
variable (d : Ground M κ)
include d

theorem answers_mem (hu : U ∈ M) : answers M κ U ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 5) → Z) =>
      Answer (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4)) (v none)) := by
    unfold Answer relates
    firstOrder
  exact c.sep d.model.1 d.nodes_mem ![nodes M κ,steps M κ,levy κ,table M κ,U] (by
    intro i; fin_cases i
    exact d.nodes_mem
    exact d.steps_mem
    exact d.collapse.order.conditions
    exact d.table_mem
    exact hu)

theorem lift_open (hu : U ∈ M) : lift M κ U ∈ requests M κ := by
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      v none ∈ v (some 0) ∨ ¬ ∃ s ∈ v (some 0), pair s (v none) ∈ v (some 1)) := by firstOrder
  have h : lift M κ U ∈ M := c.sep d.model.1 d.nodes_mem ![answers M κ U,steps M κ] (by
    intro i; fin_cases i; exact d.answers_mem hu; exact d.steps_mem)
  refine openSets_iff.mpr ⟨h,fun _ k => (mem_sep.mp k).1,?_,?_⟩
  · intro r a
    by_cases t : ∃ s ∈ answers M κ U, relates (steps M κ) s r
    · obtain ⟨_,e,b⟩ := t
      exact ⟨_,mem_sep.mpr ⟨d.base.left b,.inl e⟩,b⟩
    exact ⟨_,mem_sep.mpr ⟨a,.inr t⟩,d.base.reflexive a⟩
  intro r i s j l
  refine mem_sep.mpr ⟨j,?_⟩
  rcases (mem_sep.mp i).2 with k | k
  · obtain ⟨_,a,_,b,x,y,z⟩ := (mem_sep.mp k).2
    exact .inl (mem_sep.mpr ⟨j,_,a,_,b,x,d.base.chain l y,d.monotone b l z⟩)
  exact .inr fun ⟨_,a,b⟩ => k ⟨_,a,d.base.chain b l⟩

theorem below (h : LevyGeneric M κ H) (i : r ∈ quotient M κ H)
    (hd : D ∈ residualOpens M κ H) (n : Names (nodes M κ) U H D) :
    ∃ s ∈ answers M κ U, relates (steps M κ) s r := by
  obtain ⟨_,a,b,_⟩ := openSets_iff.mp hd
  obtain ⟨t,k,l⟩ := b _ i
  have j := a _ k
  obtain ⟨x,hx,e⟩ := (n _ (quotient_sub j)).mp k
  obtain ⟨u,o,v,w⟩ := (sepOrder_iff.mp l).2 _ j ((d.raw h).reflexive j)
  obtain ⟨s,y,z,f⟩ := (mem_sep.mp o).2 _ hx
  exact ⟨_,mem_sep.mpr ⟨y,_,quotient_sub j,_,h.cond _ hx,e,
    d.base.chain z (Successor.imposed.mp v).1,f⟩,d.base.chain z (Successor.imposed.mp w).1⟩

theorem lifted (gen : Gen M κ g) (f : Second M κ g F)
    (hd : D ∈ residualOpens M κ (⋃₀ F)) (n : Names (nodes M κ) U (⋃₀ F) D)
    (hr : r ∈ joined M κ g F) (i : r ∈ lift M κ U) :
    r ∈ answers M κ U ∧ ∀ t ∈ nodes M κ, ∀ x ∈ levy κ, pair t x ∈ U →
      relates (steps M κ) r t → Covers M κ x r → t ∈ joined M κ g F ∧ t ∈ D := by
  refine ⟨(mem_sep.mp i).2.resolve_right (fun a =>
    a (d.below (d.full gen f) (d.keep gen f hr) hd n)),?_⟩
  intro t j x l e w z
  exact ⟨(d.generic gen f).upward _ hr _ j w,
    (n _ j).mpr ⟨_,(d.read gen f l).mpr ⟨_,hr,z⟩,e⟩⟩

end Ground
end
end UniversalDet.Foundations.Double
