import V3Main.CohenHered
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Limit.Packing UniversalDet.MitchellChoice UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Collapse CanonicalContinuum.Definition
variable {D W G M P R B C X A I J F S H K p q r x y z i j t k a b : Z}
variable {α β γ δ κ ε η : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Ω₀" => Ordinal.omega0

open UniversalDet.Measure UniversalDet.TA UniversalDet.Foundations UniversalDet.Foundations.Berkeley
open UniversalDet.Expanded UniversalDet.OrdinalDefinition V3Transfer
variable {U V L E T : Z}
local notation "w₀" => omegaZ
open CanonicalContinuum.Binary hiding base top add unused separate generic_split large small_against union_small compatible chain
open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
local notation "E₀" => ε.toZFSet
local notation "𝟚" => natZ 2
local notation "P₀" => CanonicalContinuum.Binary.conditions M w₀ E₀
local notation "R₀" => reverse P₀
local notation "V₁" => extension M G

open V3Invariant

open UniversalDet.MitchellChoice.Descent UniversalDet.Search.Code.Foundation
local notation "J₀" => V3Invariant.J B

open V3Reflection CanonicalContinuum.Labels
local notation "JI" => V3Invariant.J
local notation "II" => V3Invariant.I
local notation "e₀" => V3Invariant.Two

open UniversalDet.Revised UniversalDet.Revised.Games

namespace Exchange
def flip (I J p : Z) := (Binary.Graph J I).sep fun t =>
  ∃ i ∈ I, ∃ j ∈ J, ∃ b ∈ 𝟚, t = pair (pair j i) b ∧ pair (pair i j) b ∈ p

theorem entry (s : p ⊆ Binary.Graph I J) :
    pair (pair y x) z ∈ flip I J p ↔ pair (pair x y) z ∈ p := by
  constructor
  · intro t
    obtain ⟨i,_,j,_,b,_,h,k⟩ := (mem_sep.mp t).2
    obtain ⟨a,rfl⟩ := pair_inj.mp h
    obtain ⟨rfl,rfl⟩ := pair_inj.mp a
    exact k
  intro t
  obtain ⟨u,k⟩ := pair_mem_prod.mp (s t)
  obtain ⟨a,b⟩ := pair_mem_prod.mp u
  exact mem_sep.mpr ⟨pair_mem_prod.mpr ⟨pair_mem_prod.mpr ⟨b,a⟩,k⟩,x,a,y,b,z,k,rfl,t⟩

theorem twice (s : p ⊆ Binary.Graph I J) :
    flip J I (flip I J p) = p := by
  ext x
  by_cases h : x ∈ Binary.Graph I J
  · obtain ⟨y,b,z,_,rfl⟩ := mem_prod.mp h
    obtain ⟨i,_,j,_,rfl⟩ := mem_prod.mp b
    exact (entry (show flip I J p ⊆ Binary.Graph J I from fun _ k => (mem_sep.mp k).1)).trans (entry s)
  exact iff_of_false (fun k => h (mem_sep.mp k).1) (fun k => h (s k))

def Pos (M I J : Z) := (Matrix.space M (Binary.Graph I J)).sep fun p =>
  UniqueValues p ∧ ∃ i ∈ w₀, Lists M i p

theorem carries (m : ModelsZF M) (u : I ∈ M) (v : J ∈ M) (t : p ∈ Pos M I J) :
    flip I J p ∈ Pos M J I := by
  obtain ⟨c,d,n,e,F,f,g,k⟩ := mem_sep.mp t
  obtain ⟨s,j⟩ := in_space.mp c
  have b := natZ_mem m 2
  have w : Binary.Graph J I ∈ M := m.product (m.product v u) b
  have a : flip I J p ∈ M := by
    unfold flip
    apply Boundary.Rel.sep m w
    model
  refine mem_sep.mpr ⟨in_space.mpr ⟨fun _ h => (mem_sep.mp h).1,a⟩,?_,n,e,?_⟩
  · intro r x y i h
    obtain ⟨z,l,_,_,rfl⟩ := mem_prod.mp (pair_mem_prod.mp (mem_sep.mp i).1).1
    exact d ((entry s).mp i) ((entry s).mp h)
  have o := m.trans _ m.omega_mem e
  let P := (prod n (flip I J p)).sep fun r =>
    ∃ q ∈ n, ∃ i ∈ I, ∃ z ∈ J, ∃ a ∈ 𝟚,
      r = pair q (pair (pair z i) a) ∧ pair q (pair (pair i z) a) ∈ F
  have h : P ∈ M := by
    apply Boundary.Rel.sep m (m.product o a)
    model
  refine ⟨P,h,?_,?_⟩
  · intro x y z i l
    obtain ⟨q,_,r,_,t,_,a,_,e₁,v₁⟩ := (mem_sep.mp i).2
    obtain ⟨q',_,r',_,t',_,a',_,e₂,v₂⟩ := (mem_sep.mp l).2
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e₁
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e₂
    obtain ⟨e,rfl⟩ := pair_inj.mp (g v₁ v₂)
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    rfl
  intro x h
  obtain ⟨i,r,t,l,y,b,rfl,w⟩ := (mem_sep.mp h).2
  obtain ⟨q,a,d⟩ := k _ w
  exact ⟨q,a,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨a,h⟩,q,a,i,r,t,l,y,b,rfl,d⟩⟩

theorem monotone (o : p ⊆ q) : flip I J p ⊆ flip I J q := by
  intro x h
  obtain ⟨a,i,u,j,v,b,c,e,g⟩ := mem_sep.mp h
  exact mem_sep.mpr ⟨a,i,u,j,v,b,c,e,o g⟩

theorem isomorphism (m : ModelsZFC M) (e : E₀ ∈ M) (l : Ω₀ < ε) :
    graphOn P₀ (flip w₀ E₀) ∈ M ∧
    (∀ p ∈ P₀, flip w₀ E₀ p ∈ Pos M E₀ w₀) ∧
    (∀ q ∈ Pos M E₀ w₀, ∃! p, p ∈ P₀ ∧ flip w₀ E₀ p = q) ∧
    ∀ p ∈ P₀, ∀ q ∈ P₀, p ⊆ q ↔ flip w₀ E₀ p ⊆ flip w₀ E₀ q := by
  have o := m.1.omega_mem
  have d := natZ_mem m.1 2
  have r₀ : Binary.Graph E₀ w₀ ∈ M := m.1.product (m.1.product e o) d
  have k := (Bits.base (Bits.context m e l)).order.conditions
  have r (p : Z) (h : p ∈ P₀) := twice (I := w₀) (J := E₀) (in_space.mp (mem_sep.mp h).1).1
  refine ⟨Boundary.graph_mem m.1 k (by have z := m.1; unfold flip; model),
    fun _ v => carries m.1 o e v,?_,?_⟩
  · intro q h
    have b := carries m.1 e o h
    refine ⟨_,⟨b,twice (in_space.mp (mem_sep.mp h).1).1⟩,?_⟩
    intro p a
    exact (r _ a.1).symm.trans (congrArg _ a.2)
  intro p u q v
  refine ⟨monotone,fun h => ?_⟩
  have z := monotone h (I := E₀) (J := w₀)
  rwa [r _ u,r _ v] at z

end Exchange

end
end V3Main
