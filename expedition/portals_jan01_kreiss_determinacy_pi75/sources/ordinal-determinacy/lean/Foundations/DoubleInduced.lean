import Foundations.DoubleProject

/-! Evaluation of any set of two-step conditions along a tower generic. -/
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

def induced (M : Z) (κ : Ord) (g D : Z) := (Body M κ g).sep fun H =>
  ∃ p ∈ g, ∃ τ ∈ rankIn M κ, pair p τ ∈ D ∧ H = val g τ

theorem induced_mem (w : Founded M κ g) (hd : D ∈ extension M g) :
    induced M κ g D ∈ extension M g := by
  have m := w.forcing.zf w.gen
  have i := w.forcing.ground w.gen
  have t := w.forcing.generic_mem w.gen
  let K := rankIn M κ
  have h := i (w.model.1.rank_mem w.card.2.1.1)
  have c : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      ∃ p ∈ v (some 0), ∃ τ ∈ v (some 1), pair p τ ∈ v (some 2) ∧
        pair τ (v none) ∈ v (some 3)) := by firstOrder
  have b := (Partials.base w).order.conditions
  have e : induced M κ g D = (Body M κ g).sep fun H =>
      ∃ p ∈ g, ∃ τ ∈ K, pair p τ ∈ D ∧ pair τ H ∈ graphOn K (val g) := by
    ext H
    simp only [induced,mem_sep,pair_graphOn]
    exact ⟨fun ⟨a,_,l,_,k,u,v⟩ => ⟨a,_,l,_,k,u,k,v⟩,fun ⟨a,_,l,_,k,u,_,v⟩ => ⟨a,_,l,_,k,u,v⟩⟩
  rw [e]
  exact c.sep m b ![g,K,D,graphOn K (val g)] (by
    intro j; fin_cases j; exact t; exact h; exact hd; exact Seed.val_graph m h t)

namespace Ground
variable (d : Ground M κ)
include d

theorem represent (gen : Gen M κ g) (h : H ∈ Body M κ g) :
    ∃ p ∈ g, ∃ τ, pair p τ ∈ nodes M κ ∧ val g τ = H := by
  obtain ⟨τ,i,rfl⟩ := small_name (d.run gen) d.count d.unb h
  obtain ⟨p,j,l⟩ := d.exists_valid gen i h
  exact ⟨_,j,_,node.mpr ⟨gen.cond _ j,i,l⟩,rfl⟩

theorem extend (gen : Gen M κ g) (hp : p ∈ g) (h : pair p τ ∈ nodes M κ)
    (hq : q ∈ g) (k : pair q σ ∈ nodes M κ) (s : val g τ ⊆ val g σ) :
    ∃ r ∈ g, relates (steps M κ) (pair r σ) (pair p τ) ∧
      relates (steps M κ) (pair r σ) (pair q σ) := by
  obtain ⟨a,i,e⟩ := d.exists_above gen (node.mp k).2.1 (node.mp h).2.1 s
  obtain ⟨b,j,l,t⟩ := gen.directed _ hp _ hq
  obtain ⟨r,u,x,y⟩ := gen.directed _ j _ i
  obtain ⟨v,f⟩ := lower k (gen.cond _ u) (d.tower.chain x t)
  exact ⟨_,u,(step v h).mpr ⟨d.tower.chain x l,fun _ z w =>
    e _ z (z.upward _ w _ (gen.cond _ i) y)⟩,f⟩

theorem induce (gen : Gen M κ g) (hd : D ∈ requests M κ)
    (h : H ∈ Body M κ g) : ∃ J ∈ induced M κ g D, H ⊆ J := by
  obtain ⟨p,hp,τ,k,rfl⟩ := d.represent gen h
  obtain ⟨a,c⟩ := openSets_iff.mp (d.project k hd)
  obtain ⟨q,hq,i⟩ := gen.meet _ a c
  obtain ⟨σ,l,u,t⟩ := solution gen hp hq i
  have w := (openSets_iff.mp hd).2.1 _ u
  have y := (node.mp w).2.2 _ gen hq
  exact ⟨_,mem_sep.mpr ⟨y,_,hq,_,l,u,rfl⟩,((step w k).mp t).2 _ gen hq⟩

end Ground
end
end UniversalDet.Foundations.Double
