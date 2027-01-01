import Foundations.DoubleOrder

/-! Project a dense open request below a two-step condition onto
the tower, retaining witnesses for use on a common rank trace. -/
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

abbrev requests (M : Z) (κ : Ord) := openSets M (nodes M κ) (steps M κ)

def solves (M : Z) (κ : Ord) (D t p q : Z) :=
  (¬ ∃ r ∈ space M κ, relates (Tower.order M κ) r q ∧ relates (Tower.order M κ) r p) ∨
    ∃ σ ∈ rankIn M κ, pair q σ ∈ D ∧ relates (steps M κ) (pair q σ) t

def projected (M : Z) (κ : Ord) (D p τ : Z) :=
  (space M κ).sep (solves M κ D (pair p τ) p)

theorem lower (h : pair p τ ∈ nodes M κ) (a : q ∈ space M κ)
    (i : relates (Tower.order M κ) q p) :
    pair q τ ∈ nodes M κ ∧ relates (steps M κ) (pair q τ) (pair p τ) := by
  obtain ⟨b,c,e⟩ := node.mp h
  have k := node.mpr ⟨a,c,fun _ gen j => e _ gen (gen.upward _ j _ b i)⟩
  exact ⟨k,(step k h).mpr ⟨i,fun _ _ _ _ x => x⟩⟩

theorem solution (gen : Gen M κ g) (hp : p ∈ g) (hq : q ∈ g)
    (j : q ∈ projected M κ D p τ) :
    ∃ σ ∈ rankIn M κ, pair q σ ∈ D ∧ relates (steps M κ) (pair q σ) (pair p τ) := by
  obtain ⟨_,h,u,v⟩ := gen.directed _ hq _ hp
  exact (mem_sep.mp j).2.resolve_left (fun l => l ⟨_,gen.cond _ h,u,v⟩)

namespace Ground
variable (d : Ground M κ)
include d

theorem requests_mem : requests M κ ∈ M := openSets_in d.model.1 d.nodes_mem d.steps_mem

theorem projected_mem (h : pair p τ ∈ nodes M κ) (hd : D ∈ M) : projected M κ D p τ ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 7) → Z) =>
      (¬ ∃ r ∈ v (some 0), pair r (v none) ∈ v (some 1) ∧ pair r (v (some 2)) ∈ v (some 1)) ∨
        ∃ σ ∈ v (some 3), ∃ x ∈ v (some 4), x = pair (v none) σ ∧
          pair x (v (some 5)) ∈ v (some 6)) := by firstOrder
  have l (v : Option (Fin 7) → Z) :
      (∃ σ ∈ v (some 3), ∃ x ∈ v (some 4), x = pair (v none) σ ∧
          pair x (v (some 5)) ∈ v (some 6)) =
      (∃ σ ∈ v (some 3), pair (v none) σ ∈ v (some 4) ∧
          pair (pair (v none) σ) (v (some 5)) ∈ v (some 6)) := by
    apply propext
    exact ⟨fun ⟨_,a,_,b,rfl,i⟩ => ⟨_,a,b,i⟩,fun ⟨_,a,b,i⟩ => ⟨_,a,_,b,rfl,i⟩⟩
  simp only [l] at c
  exact c.sep d.model.1 d.tower.order.conditions
    ![space M κ,Tower.order M κ,p,rankIn M κ,D,pair p τ,steps M κ] (by
      intro i; fin_cases i
      exact d.tower.order.conditions
      exact d.tower.order.order
      exact d.tower.point (node.mp h).1
      exact d.cap
      exact hd
      exact d.base.point h
      exact d.steps_mem)

theorem project (h : pair p τ ∈ nodes M κ) (hd : D ∈ requests M κ) :
    projected M κ D p τ ∈ Subtower.opens M κ := by
  obtain ⟨i,c,l,e⟩ := openSets_iff.mp hd
  refine openSets_iff.mpr ⟨d.projected_mem h i,fun _ k => (mem_sep.mp k).1,?_,?_⟩
  · intro q a
    by_cases w : ∃ r ∈ space M κ, relates (Tower.order M κ) r q ∧ relates (Tower.order M κ) r p
    · obtain ⟨r,j,u,v⟩ := w
      obtain ⟨y,t⟩ := lower h j v
      obtain ⟨x,hx,s⟩ := l _ y
      have b := c _ hx
      obtain ⟨z,σ,rfl⟩ := parts b
      exact ⟨_,mem_sep.mpr ⟨(node.mp b).1,.inr ⟨_,(node.mp b).2.1,hx,d.base.chain s t⟩⟩,
        d.tower.chain ((step b y).mp s).1 u⟩
    exact ⟨_,mem_sep.mpr ⟨a,.inl w⟩,d.tower.reflexive a⟩
  intro q a r b l
  refine mem_sep.mpr ⟨b,?_⟩
  rcases (mem_sep.mp a).2 with n | ⟨σ,f,j,k⟩
  · exact .inl fun ⟨_,x,u,v⟩ => n ⟨_,x,d.tower.chain u l,v⟩
  obtain ⟨m,t⟩ := lower (c _ j) b l
  exact .inr ⟨_,f,e _ j _ m t,d.base.chain t k⟩

end Ground
end
end UniversalDet.Foundations.Double
