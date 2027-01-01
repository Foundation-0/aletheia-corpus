import Continuum.OpenCore
namespace CanonicalContinuum.Parameters
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0

def signals (M P R I : Z) := filterPairs (prod I P) fun i p =>
  ∃ X ∈ opens M P R, Numbered M X i ∧ p ∈ X

namespace Basis
local notation "O" => opens M P R
local notation "R₀" => order M O I
local notation "F₀" => traceFilter M P R I G
variable (d₀ : Basis M N P R I)
include d₀

theorem signals_in (c : Core M N) : signals M P R I ∈ N := by
  have e : Expressible (fun M (v : Option (Option (Fin 1)) → Z) =>
      ∃ X ∈ v (some (some 0)), Numbered M X (v (some none)) ∧ v none ∈ X) := by
    apply Expressible.bounded
    apply Expressible.conj (numbered_code _ _)
    firstOrder
  have f := d₀.index.set
  have a := d₀.points
  apply c.absorb (c.inner.product (c.contains f) d₀.forcing.order.conditions) _
    (by unfold signals filterPairs; exact sep_subset)
  apply od_iff.mpr
  apply pairs c.ambient (od_iff.mp (HOD.od f)) (od_iff.mp a)
  exact substitute (Pred.of_code c.ambient e) (v := fun _ => O) (fun _ =>
    od_iff.mp (opens_od c.ambient a d₀.relation))

theorem trace_in (c : Core M N) (g : Generic N P R G) (v : ModelsZF V) (s : N ⊆ V)
    (k : G ∈ V) : F₀ ∈ V := by
  have h : F₀ = readBits I G (signals M P R I) := by
    ext i
    rw [traceFilter,readBits,mem_sep,mem_sep]
    apply and_congr_right
    intro a
    constructor
    · rintro ⟨X,x,n,p,u,w⟩
      exact ⟨_,u,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨a,g.cond _ u⟩,_,x,n,w⟩⟩
    rintro ⟨p,u,q⟩
    obtain ⟨_,X,x,n,w⟩ := pair_filterPairs.mp q
    exact ⟨_,x,n,_,u,w⟩
  rw [h]
  exact read_mem v (s (c.contains d₀.index.set)) k (s (d₀.signals_in c))

theorem contained (c : Core M N) (g : Generic N P R G) (v : ModelsZF V) (s : N ⊆ V)
    (k : G ∈ V) : extension (HOD M) F₀ ⊆ V :=
  evaluations_subset (eval_extension _ _) v (fun _ i => s (c.contains i))
    (d₀.trace_in c g v s k)

end Basis

end
end CanonicalContinuum.Parameters
