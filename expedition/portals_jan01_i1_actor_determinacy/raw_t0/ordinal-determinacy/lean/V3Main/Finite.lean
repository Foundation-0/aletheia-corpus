import V3Main.Pull
import Continuum.ArbitraryTop
import V3Invariant.Escape
import V3Transfer.Many
import Continuum.Relative
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Limit.Packing UniversalDet.MitchellChoice UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Collapse CanonicalContinuum.Definition
variable {D W G M P R B C X A I J F S H K p q r x y z i j t k a b : Z}
variable {α β γ δ κ ε η : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Ω₀" => Ordinal.omega0

open CanonicalContinuum.Arithmetic CanonicalContinuum.Matrix CanonicalContinuum.Labels
open V3Reflection UniversalDet.OrdinalDefinition
variable {T Y c : Z}
open UniversalDet.Search.Code.Small CanonicalContinuum.Long
variable {L E U V q₀ : Z}
local notation "w₀" => omegaZ

open Tracks

open UniversalDet.Measure UniversalDet.TA UniversalDet.Foundations
open UniversalDet.MitchellChoice.Descent UniversalDet.Search.Code.Foundation
open UniversalDet.Foundations.Berkeley UniversalDet.Expanded
open V3Invariant
variable {W₁ W₂ S₁ : Z}
local notation "Λ" => κ.toZFSet
local notation "J₀" => V3Invariant.J B
namespace Trace

open CanonicalContinuum.Referee
variable {π : Z → Prop} {σ : Type}

open V3Transfer
open UniversalDet.Search.Code.Collapse
variable {T₁ : Z}
local notation "P₀" => Binary.conditions W w₀ ε.toZFSet
local notation "R₀" => reverse P₀
local notation "V₁" => extension W H

theorem finite_graph (m : ModelsZF W) (d : ModelsZF D) (t : ε.toZFSet ∈ D)
    (r : ε.toZFSet ∈ W) (a : p ∈ P₀) : p ∈ Binary.conditions D w₀ ε.toZFSet := by
  have s := m.product (m.product m.omega_mem r) (natZ_mem m 2)
  have u := d.product (d.product d.omega_mem t) (natZ_mem d 2)
  obtain ⟨y,b,q,h⟩ := Binary.member.mp a
  obtain ⟨F,f,c⟩ := Bits.small_pos m s y b h
  rw [positions_eq m d u s] at f
  have z := d.trans _ (positions_in d u) f
  have pD : p ∈ D := by
    have l : p = (Binary.Graph w₀ ε.toZFSet).sep fun x => ∃ i ∈ w₀, pair i x ∈ F := by
      ext x
      exact ⟨fun j => mem_sep.mpr ⟨b j,(c x (b j)).mp j⟩,fun j =>
        (c x (mem_sep.mp j).1).mpr (mem_sep.mp j).2⟩
    have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
        ∃ i ∈ v (some 0), pair i (v none) ∈ v (some 1)) := by firstOrder
    rw [l]
    exact e.sep d u ![w₀,F] (by intro i; fin_cases i; exact d.omega_mem; exact z)
  obtain ⟨i,hi,j⟩ := (mem_sep.mp f).2
  obtain ⟨n,rfl⟩ := omegaZ_cases hi
  refine Binary.member.mpr ⟨pD,b,q,n,Ordinal.natCast_lt_omega0 _,F,z,isFunc_unique j,?_⟩
  intro x v
  obtain ⟨i,_,k⟩ := (c x (b v)).mp v
  exact ⟨i,(pair_mem_prod.mp (j.1 k)).1,k⟩

theorem same_poset (m : ModelsZF W) (d : ModelsZF D) (t : ε.toZFSet ∈ D)
    (r : ε.toZFSet ∈ W) :
    P₀ = Binary.conditions D w₀ ε.toZFSet ∧ P₀ ∈ D ∧ R₀ ∈ D := by
  have eq : P₀ = Binary.conditions D w₀ ε.toZFSet := by
    ext p
    exact ⟨finite_graph m d t r,finite_graph d m r t⟩
  have u : P₀ ∈ D := eq.symm ▸ Binary.conditions_mem d d.omega_mem t
  exact ⟨eq,u,(reverse_order d u).order⟩

theorem def_named (s : D ⊆ W) : Def W (fun x => x ∈ D) X ↔ Expanded.Named.Defines D W X := by
  rw [Definition.def_iff]
  constructor
  · rintro ⟨x,n,φ,v,_,p,h⟩
    exact ⟨x,n,φ,v,p,h⟩
  rintro ⟨x,n,φ,v,p,h⟩
  exact ⟨x,n,φ,v,fun i => s (p i),p,h⟩

theorem abundance (j : Integration.Joint Ω D K W) (a : Actual D W G)
    (c : Omega.Big W κ) (n : NormalFamily W Λ X) (ne : X.Nonempty)
    (h : Def W (fun x => x ∈ D) X) : Lists W X (TA.powers W Λ) := by
  have m := j.zfc.1
  obtain ⟨_,_,_,_,A,b,f,_,_,q⟩ := Expanded.patterns j a c.card c.uncountable c.reg
  have l := q.1.2.1 X ne ((def_named a.sub).mp h)
    ((Expanded.Named.family_iff m c.card c.uncountable.le c.reg n.1).mpr
      (fun _ i => ⟨ordinary (n.2 _ i).toIsMeasure.toUltra,(n.2 _ i).tails⟩))
  obtain ⟨r,p,_⟩ := Expanded.Named.sectioned m c.card.1 b f n.1 l
  exact ⟨_,r,isFunc_unique p.1,p.2⟩

end Trace
end
end V3Main
