import Foundations.ResidualPool

/-! For a downward closed set of two-step conditions, the tower can
decide whether a refinement in the set is possible. -/
namespace UniversalDet.Foundations.Residual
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
open Double
variable {s : Z}

def Down (P R D : Z) := (∀ r ∈ D, r ∈ P) ∧
  ∀ r ∈ D, ∀ s ∈ P, relates R s r → s ∈ D

def ideals (M : Z) (κ : Ord) :=
  ((nodes M κ).powerset ∩ M).sep (Down (nodes M κ) (steps M κ))

theorem ideal : D ∈ ideals M κ ↔ D ∈ M ∧ Down (nodes M κ) (steps M κ) D := by
  rw [ideals,mem_sep,mem_inter,mem_powerset]
  exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨fun _ k => h.2.1 _ k,h.1⟩,h.2⟩⟩

theorem ideals_mem (d : Ground M κ) : ideals M κ ∈ M := by
  have c : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      Down (v (some 0)) (v (some 1)) (v none)) := by unfold Down relates; firstOrder
  exact c.sep d.model.1 (d.model.1.power _ d.nodes_mem) ![nodes M κ,steps M κ]
    (by intro j; fin_cases j; exact d.nodes_mem; exact d.steps_mem)

theorem request_ideal (h : D ∈ Double.requests M κ) : D ∈ ideals M κ :=
  ideal.mpr ⟨(openSets_iff.mp h).1,(openSets_iff.mp h).2.1,(openSets_iff.mp h).2.2.2⟩

def witness (R D t q σ : Z) := ∃ r ∈ D, r = pair q σ ∧ relates R r t

def can (R K D t q : Z) := ∃ σ ∈ K, witness R D t q σ

def settled (Q B R K D t q : Z) :=
  can R K D t q ∨ ¬ ∃ p ∈ Q, relates B p q ∧ can R K D t p

def decision (M : Z) (κ : Ord) (D t : Z) :=
  (space M κ).sep (settled (space M κ) (Tower.order M κ) (steps M κ) (rankIn M κ) D t)

theorem can_down (d : Ground M κ) (hd : D ∈ ideals M κ) (a : q ∈ space M κ)
    (b : relates (Tower.order M κ) q p) (k : can (steps M κ) (rankIn M κ) D t p) :
    can (steps M κ) (rankIn M κ) D t q := by
  obtain ⟨σ,i,r,j,rfl,l⟩ := k
  obtain ⟨x,y⟩ := lower (d.base.left l) a b
  exact ⟨_,i,_,(ideal.mp hd).2.2 _ j _ x y,rfl,d.base.chain y l⟩

theorem decide_open (d : Ground M κ) (hd : D ∈ ideals M κ) (ht : t ∈ nodes M κ) :
    decision M κ D t ∈ Subtower.opens M κ := by
  have c : Expressible (fun _ (v : Option (Fin 6) → Z) =>
      settled (v (some 0)) (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4)) (v (some 5))
        (v none)) := by unfold settled can witness relates; firstOrder
  have e : decision M κ D t ∈ M := c.sep d.model.1 d.tower.order.conditions
    ![space M κ,Tower.order M κ,steps M κ,rankIn M κ,D,t] (by
      intro i; fin_cases i
      exact d.tower.order.conditions
      exact d.tower.order.order
      exact d.steps_mem
      exact d.cap
      exact (ideal.mp hd).1
      exact d.base.point ht)
  refine openSets_iff.mpr ⟨e,fun _ k => (mem_sep.mp k).1,?_,?_⟩
  · intro q a
    by_cases k : ∃ p ∈ space M κ, relates (Tower.order M κ) p q ∧ can (steps M κ) (rankIn M κ) D t p
    · obtain ⟨_,i,l,b⟩ := k
      exact ⟨_,mem_sep.mpr ⟨i,.inl b⟩,l⟩
    exact ⟨_,mem_sep.mpr ⟨a,.inr k⟩,d.tower.reflexive a⟩
  intro p h q a l
  refine mem_sep.mpr ⟨a,?_⟩
  rcases (mem_sep.mp h).2 with u|u
  · exact .inl (can_down d hd a l u)
  exact .inr fun ⟨_,i,x,y⟩ => u ⟨_,i,d.tower.chain x l,y⟩

theorem decided (d : Ground M κ) (gen : Gen M κ g) (hd : D ∈ ideals M κ)
    (hq : q ∈ g) (j : q ∈ decision M κ D t)
    (hp : p ∈ g) (k : can (steps M κ) (rankIn M κ) D t p) :
    can (steps M κ) (rankIn M κ) D t q := by
  obtain ⟨_,i,x,y⟩ := gen.directed _ hq _ hp
  have a := gen.cond _ i
  exact (mem_sep.mp j).2.resolve_right fun z => z ⟨_,a,x,can_down d hd a y k⟩

end
end UniversalDet.Foundations.Residual
