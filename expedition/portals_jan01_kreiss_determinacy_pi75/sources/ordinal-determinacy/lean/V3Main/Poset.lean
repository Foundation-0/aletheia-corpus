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

theorem poset_size (m : ModelsZFC M) (h : CardinalIn M ε) (b : Ω₀ < ε) :
    Size M P₀ ε := by
  have d := Bits.context m h.1 b
  have k := (Bits.base d).order.conditions
  have z := m.1
  let F := (prod P₀ E₀).sep fun t => ∃ p ∈ P₀, ∃ j ∈ E₀,
    t = pair p j ∧ p = ({pair (pair (natZ 0) j) (natZ 0)} : Z)
  have f : F ∈ M := by
    have u := h.1
    have r := natZ_mem z 0
    apply Boundary.Rel.sep z (z.product k h.1)
    model
  have q : Lists M P₀ E₀ := by
    refine ⟨_,f,?_,?_⟩
    · intro p i j x y
      obtain ⟨_,_,_,_,s,l⟩ := (mem_sep.mp x).2
      obtain ⟨_,_,_,_,t,u⟩ := (mem_sep.mp y).2
      obtain ⟨rfl,rfl⟩ := pair_inj.mp s
      obtain ⟨rfl,rfl⟩ := pair_inj.mp t
      exact (pair_inj.mp (pair_inj.mp (singleton_inj.mp (l.symm.trans u))).1).2
    intro j a
    have o := Bits.add d (Bits.top d).1 (natZ_in_omega 0) a (natZ_lt.mpr (show 0 < 2 by decide))
      (by rintro ⟨u,r⟩; exact notMem_empty _ r)
    rw [insert_empty_eq] at o
    exact ⟨_,o,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨o,a⟩,_,o,j,a,rfl,rfl⟩⟩
  exact ⟨h.1,Bits.force_bound m h.1 b.le,fun _ l p =>
    (p.chain q z (low z h.1 l) k h.1).contra z h l⟩

end
end V3Main
