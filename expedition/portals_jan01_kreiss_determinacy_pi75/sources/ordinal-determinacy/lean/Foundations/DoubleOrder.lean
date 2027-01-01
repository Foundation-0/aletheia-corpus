import Foundations.DoubleNodes

/-! The two-step preorder and its greatest condition. -/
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

theorem above_express (a b p x y : ι) :
    Expressible (fun W v => forces W (v a) (v b) (v p) above_code.choose ![v x,v y]) := by
  have h := forces_code above_code.choose a b p ![x,y]
  have e (v : Env ι) : v ∘ ![x,y] = ![v x,v y] := by funext i; fin_cases i <;> rfl
  simp only [e] at h
  exact h

def zeroName : Z := check unitCondition (levy 0)
def unitNode : Z := pair unitCondition zeroName

namespace Ground
variable (d : Ground M κ)
include d

theorem steps_mem : steps M κ ∈ M := by
  let A := space M κ
  let B := Tower.order M κ
  let K := rankIn M κ
  let N := nodes M κ
  let L := (prod N N).sep fun z =>
    ∃ x ∈ N, ∃ y ∈ N, z = pair x y ∧
    ∃ p ∈ A, ∃ q ∈ A, ∃ τ ∈ K, ∃ σ ∈ K, x = pair p τ ∧ y = pair q σ ∧
      pair p q ∈ B ∧ tests M κ p above_code.choose ![τ,σ]
  have c : Expressible (fun W (v : Option (Fin 4) → Z) =>
      ∃ x ∈ v (some 3), ∃ y ∈ v (some 3), v none = pair x y ∧
      ∃ p ∈ v (some 0), ∃ q ∈ v (some 0), ∃ τ ∈ v (some 2), ∃ σ ∈ v (some 2),
        x = pair p τ ∧ y = pair q σ ∧ pair p q ∈ v (some 1) ∧
        forces W (v (some 0)) (v (some 1)) p above_code.choose ![τ,σ]) := by
    iterate 2 apply Expressible.bounded
    apply Expressible.conj (by firstOrder)
    iterate 4 apply Expressible.bounded
    iterate 3 apply Expressible.conj (by firstOrder)
    apply above_express
  have h : L ∈ M := c.sep d.model.1 (d.model.1.product d.nodes_mem d.nodes_mem) ![A,B,K,N] (by
    intro i; fin_cases i
    exact d.tower.order.conditions
    exact d.tower.order.order
    exact d.cap
    exact d.nodes_mem)
  suffices steps M κ = L by rwa [this]
  ext z
  unfold steps filterPairs L
  constructor
  · intro l
    obtain ⟨e,x,y,rfl,p,a,q,b,τ,i,σ,j,t,u,k,r⟩ := mem_sep.mp l
    exact mem_sep.mpr ⟨e,_,(pair_mem_prod.mp e).1,_,(pair_mem_prod.mp e).2,
      rfl,_,a,_,b,_,i,_,j,t,u,k,(d.above_iff a i j).mpr r⟩
  intro l
  obtain ⟨e,x,_,y,_,rfl,p,a,q,b,τ,i,σ,j,t,u,k,r⟩ := mem_sep.mp l
  exact mem_sep.mpr ⟨e,_,_,rfl,_,a,_,b,_,i,_,j,t,u,k,(d.above_iff a i j).mp r⟩

theorem base : Base M (nodes M κ) (steps M κ) := by
  have dom : steps M κ ⊆ prod (nodes M κ) (nodes M κ) := by
    unfold steps filterPairs; exact sep_subset
  refine ⟨d.model.1,d.nodes_mem,d.steps_mem,dom,?_,?_⟩
  · intro x h
    obtain ⟨p,τ,rfl⟩ := parts h
    exact (step h h).mpr ⟨d.tower.reflexive (node.mp h).1,fun _ _ _ _ i => i⟩
  intro x y z l r
  obtain ⟨a,b⟩ := pair_mem_prod.mp (dom l)
  have c := (pair_mem_prod.mp (dom r)).2
  obtain ⟨_,_,rfl⟩ := parts a
  obtain ⟨_,_,rfl⟩ := parts b
  obtain ⟨_,_,rfl⟩ := parts c
  obtain ⟨p,h⟩ := (step a b).mp l
  obtain ⟨q,k⟩ := (step b c).mp r
  exact (step a c).mpr ⟨d.tower.chain p q,fun _ gen i _ j =>
    h _ gen i (k _ gen (gen.upward _ i _ (node.mp b).1 p) j)⟩

theorem init : zeroName ∈ rankIn M κ :=
  check_mem (Magidor.cut d.model.1 d.card) (mem_sep.mp d.top.1).1
    (small_levy d.model.1 d.card (Ordinal.omega0_pos.trans d.card.1))

theorem zero (hp : p ∈ space M κ) : pair p zeroName ∈ nodes M κ := by
  refine node.mpr ⟨hp,d.init,?_⟩
  intro g gen _
  rw [zeroName,val_check (d.top.member gen)]
  exact (Partials.top (d.run gen)).1

theorem greatest : IsTop (nodes M κ) (steps M κ) unitNode := by
  have t := d.zero d.top.1
  refine ⟨t,?_⟩
  intro x h
  obtain ⟨p,τ,rfl⟩ := parts h
  obtain ⟨a,_,c⟩ := node.mp h
  refine (step h t).mpr ⟨d.top.2 _ a,?_⟩
  intro g gen i
  rw [zeroName,val_check (d.top.member gen)]
  exact (reverse_mem.mp ((Partials.top (d.run gen)).2 _ (c _ gen i))).2.2

end Ground
end
end UniversalDet.Foundations.Double
