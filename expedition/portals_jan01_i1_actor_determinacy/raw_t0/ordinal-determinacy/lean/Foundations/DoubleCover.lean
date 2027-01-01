import Foundations.DoubleGeneric
import Foundations.ForcedEntry

/-! One ground table for the full collapse generic, independent of
both filters. Each entry names a condition in the partial generic. -/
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

def table (M : Z) (κ : Ord) :=
  (prod (levy κ) (nodes M κ)).sep fun z =>
    ∃ x ∈ levy κ, ∃ r ∈ nodes M κ, z = pair x r ∧
    ∃ p ∈ space M κ, ∃ τ ∈ rankIn M κ, r = pair p τ ∧
      Persist.Entry M (space M κ) (Tower.order M κ) unitCondition τ p x

abbrev Covers (M : Z) (κ : Ord) (x r : Z) := pair x r ∈ table M κ

namespace Ground
variable (d : Ground M κ)
include d

theorem collapse : Base M (levy κ) (reverse (levy κ)) :=
  levy_order d.model.1 d.card.2.1.1

theorem table_mem : table M κ ∈ M := by
  have c : Expressible (fun W (v : Option (Fin 6) → Z) =>
      ∃ x ∈ v (some 0), ∃ r ∈ v (some 1), v none = pair x r ∧
      ∃ p ∈ v (some 2), ∃ τ ∈ v (some 3), r = pair p τ ∧
        Persist.Entry W (v (some 2)) (v (some 4)) (v (some 5)) τ p x) := by
    iterate 2 apply Expressible.bounded
    apply Expressible.conj (by firstOrder)
    iterate 2 apply Expressible.bounded
    apply Expressible.conj (by firstOrder)
    apply Persist.entry_code
  exact c.sep d.model.1 (d.model.1.product d.collapse.order.conditions d.nodes_mem)
    ![levy κ,nodes M κ,space M κ,rankIn M κ,Tower.order M κ,unitCondition] (by
      intro i; fin_cases i
      exact d.collapse.order.conditions
      exact d.nodes_mem
      exact d.tower.order.conditions
      exact d.cap
      exact d.tower.order.order
      exact d.tower.point d.top.1)

theorem covers (hx : x ∈ levy κ) (h : pair p τ ∈ nodes M κ) :
    Covers M κ x (pair p τ) ↔ ∀ g, Gen M κ g → p ∈ g → x ∈ val g τ := by
  obtain ⟨a,b,_⟩ := node.mp h
  have t := d.tower.point d.top.1
  have j := d.collapse.point hx
  have k : InModel M ![check unitCondition x,τ] := by
    intro i; fin_cases i; exact check_mem d.model.1 t j; exact Preserve.low b
  constructor
  · intro l g gen i
    obtain ⟨_,_,_,_,e,_,_,_,_,r,v⟩ := (mem_sep.mp l).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    obtain ⟨rfl,rfl⟩ := pair_inj.mp r
    have u := d.tower.sound gen i _ _ k ((Persist.entry_iff d.model.1 t j).mp v)
    change val g (check unitCondition x) ∈ val g τ at u
    rwa [val_check (d.top.member gen)] at u
  intro l
  refine mem_sep.mpr ⟨pair_mem_prod.mpr ⟨hx,h⟩,_,hx,_,h,rfl,_,a,_,b,rfl,
    (Persist.entry_iff d.model.1 t j).mpr ((d.tower.semantics d.count a _ _ k).mpr ?_)⟩
  intro g gen i
  change val g (check unitCondition x) ∈ val g τ
  rw [val_check (d.top.member gen)]
  exact l _ gen i

theorem monotone (hx : x ∈ levy κ) (l : relates (steps M κ) u r)
    (e : Covers M κ x r) : Covers M κ x u := by
  have a := d.base.left l
  have b := d.base.right l
  obtain ⟨_,_,rfl⟩ := parts a
  obtain ⟨_,_,rfl⟩ := parts b
  obtain ⟨j,k⟩ := (step a b).mp l
  exact (d.covers hx a).mpr fun _ gen i =>
    k _ gen i ((d.covers hx b).mp e _ gen (gen.upward _ i _ (node.mp b).1 j))

theorem realize (gen : Gen M κ g) (hp : p ∈ g) (h : pair p τ ∈ nodes M κ)
    (hx : x ∈ levy κ) (e : x ∈ val g τ) :
    ∃ q ∈ g, relates (steps M κ) (pair q τ) (pair p τ) ∧ Covers M κ x (pair q τ) := by
  have k : InModel M ![check unitCondition x,τ] := by
    intro i; fin_cases i
    exact check_mem d.model.1 (d.tower.point d.top.1) (d.collapse.point hx)
    exact Preserve.low (node.mp h).2.1
  have w : Holds (extension M g) (.mem (0 : Fin 2) 1) (val g ∘ ![check unitCondition x,τ]) := by
    change val g (check unitCondition x) ∈ val g τ
    rwa [val_check (d.top.member gen)]
  obtain ⟨_,a,b⟩ := (d.tower.truth gen _ _ k).mp w
  obtain ⟨q,i,l,j⟩ := gen.directed _ hp _ a
  obtain ⟨u,v⟩ := lower h (gen.cond _ i) l
  refine ⟨_,i,v,(d.covers hx u).mpr ?_⟩
  intro G t f
  have y := d.tower.sound t (t.upward _ f _ (gen.cond _ a) j) _ _ k b
  change val G (check unitCondition x) ∈ val G τ at y
  rwa [val_check (d.top.member t)] at y

end Ground
end
end UniversalDet.Foundations.Double
