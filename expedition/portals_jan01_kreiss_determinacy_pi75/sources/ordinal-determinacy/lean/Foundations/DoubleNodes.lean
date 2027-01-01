import Foundations.DoubleTest

/-! Ground conditions for the iteration of the tower with partial generics. -/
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

def nodes (M : Z) (κ : Ord) := filterPairs (prod (space M κ) (rankIn M κ)) (Valid M κ)

theorem node : pair p τ ∈ nodes M κ ↔ p ∈ space M κ ∧ τ ∈ rankIn M κ ∧ Valid M κ p τ := by
  rw [nodes,pair_filterPairs,pair_mem_prod,and_assoc]

theorem parts (h : t ∈ nodes M κ) : ∃ p τ, t = pair p τ := by
  unfold nodes filterPairs at h
  obtain ⟨p,_,τ,_,e⟩ := mem_prod.mp (mem_sep.mp h).1
  exact ⟨_,_,e⟩

theorem small (m : ModelsZF M) (sk : SupercompactIn M κ) : nodes M κ ⊆ rankIn M κ := by
  intro x h
  obtain ⟨_,_,rfl⟩ := parts h
  obtain ⟨a,b,_⟩ := node.mp h
  exact (Magidor.cut m sk).ordered (mem_sep.mp a).1 b

theorem valid_express (a b p x y z w t : ι) :
    Expressible (fun W v => forces W (v a) (v b) (v p) valid_code.choose
      ![v x,v y,v z,v w,v t]) := by
  have h := forces_code valid_code.choose a b p ![x,y,z,w,t]
  have e (v : Env ι) : v ∘ ![x,y,z,w,t] = ![v x,v y,v z,v w,v t] := by
    funext i; fin_cases i <;> rfl
  simp only [e] at h
  exact h

theorem Ground.nodes_mem (d : Ground M κ) : nodes M κ ∈ M := by
  let A := space M κ
  let B := Tower.order M κ
  let K := rankIn M κ
  let X := check unitCondition κ.toZFSet
  let Y := check unitCondition K
  let U := check unitCondition (levy κ)
  let V := check unitCondition omegaZ
  have i := d.parameters (Magidor.cut d.model.1 d.card).empty
  have h : InModel M ![A,B,K,X,Y,U,V] := by
    intro j; fin_cases j
    exact d.tower.order.conditions
    exact d.tower.order.order
    exact d.cap
    exact i 0
    exact i 1
    exact i 2
    exact i 3
  have c : Expressible (fun W (v : Option (Fin 7) → Z) =>
      ∃ p ∈ v (some 0), ∃ τ ∈ v (some 2), v none = pair p τ ∧
        forces W (v (some 0)) (v (some 1)) p valid_code.choose
          ![v (some 3),v (some 4),v (some 5),v (some 6),τ]) := by
    iterate 2 apply Expressible.bounded
    apply Expressible.conj (by firstOrder)
    apply valid_express
  have e : nodes M κ = (prod A K).sep fun r =>
      ∃ p ∈ A, ∃ τ ∈ K, r = pair p τ ∧ tests M κ p valid_code.choose (params M κ τ) := by
    ext r
    constructor
    · intro l
      obtain ⟨p,τ,rfl⟩ := parts l
      obtain ⟨a,b,t⟩ := node.mp l
      exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨a,b⟩,_,a,_,b,rfl,(d.valid_iff a b).mpr t⟩
    intro l
    obtain ⟨p,a,τ,b,rfl,t⟩ := (mem_sep.mp l).2
    exact node.mpr ⟨a,b,(d.valid_iff a b).mp t⟩
  rw [e]
  exact c.sep d.model.1 (d.model.1.product d.tower.order.conditions d.cap) _ h

def moves (M : Z) (κ : Ord) (x y : Z) :=
  ∃ p ∈ space M κ, ∃ q ∈ space M κ, ∃ τ ∈ rankIn M κ, ∃ σ ∈ rankIn M κ,
    x = pair p τ ∧ y = pair q σ ∧ relates (Tower.order M κ) p q ∧ Above M κ p τ σ

def steps (M : Z) (κ : Ord) := filterPairs (prod (nodes M κ) (nodes M κ)) (moves M κ)

theorem step (h : pair p τ ∈ nodes M κ) (k : pair q σ ∈ nodes M κ) :
    relates (steps M κ) (pair p τ) (pair q σ) ↔
      relates (Tower.order M κ) p q ∧ Above M κ p τ σ := by
  rw [relates,steps,pair_filterPairs,pair_mem_prod,and_iff_right (And.intro h k)]
  constructor
  · rintro ⟨_,_,_,_,_,_,_,_,u,v,i⟩
    obtain ⟨rfl,rfl⟩ := pair_inj.mp u
    obtain ⟨rfl,rfl⟩ := pair_inj.mp v
    exact i
  obtain ⟨a,b,_⟩ := node.mp h
  obtain ⟨c,d,_⟩ := node.mp k
  exact fun t => ⟨_,a,_,c,_,b,_,d,rfl,rfl,t⟩

end
end UniversalDet.Foundations.Double
