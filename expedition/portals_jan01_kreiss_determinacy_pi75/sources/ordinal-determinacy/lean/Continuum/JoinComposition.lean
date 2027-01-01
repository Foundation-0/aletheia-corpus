import Continuum.JoinDomainGeneric
namespace CanonicalContinuum.Composition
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
variable {v w : Z}
local notation "Z₁" => extension M G
local notation "F₀" => prod G H
local notation "C₀" => prod P K
local notation "K₂" => prod K K
local notation "R₀" => combined P R K T
local notation "V₀" => extension M (prod G H)
local notation "W₀" => extension (extension M G) H

theorem two_step (b : Base M P R) (g : Generic M P R G) (m : ModelsZFC Z₁)
    (a : Base Z₁ Q S) (h : Generic Z₁ Q S H) :
    ∃ A B L, Base M A B ∧ Generic M A B L ∧ W₀ = extension M L := by
  obtain ⟨x,i⟩ := h.nonempty
  have e : Q.Nonempty := ⟨_,h.cond _ i⟩
  have q := a.order.conditions
  obtain ⟨δ,k⟩ := Collapse.size_exists m q e
  obtain ⟨F,f,w,_⟩ := k.bijection m q e
  have d : Labelling Z₁ δ.toZFSet Q S F := ⟨a,k.mem,f,w⟩
  obtain ⟨U,j,l,t⟩ := fixed_domain b g (Successor.old_ordinal b k.mem) d.order (d.generic h)
  exact ⟨_,_,_,j,l,(d.same h).trans t⟩

theorem nested (u : Geology.Ground M N) (v : Geology.Ground N V) : Geology.Ground M V := by
  obtain ⟨m,_,_,_,b,g,rfl⟩ := u
  obtain ⟨n,_,_,_,a,h,rfl⟩ := v
  exact ⟨m,two_step b g n a h⟩

def GapReal (M V : Z) := Geology.Ground M V ∧ ∃ x ∈ V, x ⊆ omegaZ ∧ x ∉ M

theorem persists (a : GapReal M V) (h : Geology.Ground V W) :
    GapReal M W ∧ ¬ UniversalOD W ∧
    ∃ α : UniversalDet.Ord, α.toZFSet ∈ W ∧ ∀ κ > α, Omega.Big W κ →
      ∃ A, IsPayoff W κ.toZFSet A ∧ OD W A ∧ ¬ WinnerIn W κ.toZFSet A := by
  obtain ⟨u,x,i,l,t⟩ := a
  have d := nested u h
  have r := Obstruction.fails_of_new_real d (h.sub i) l t
  exact ⟨⟨d,_,h.sub i,l,t⟩,fun e => r (Obstruction.often h.zfc e),Parameters.final_segment r⟩

end
end CanonicalContinuum.Composition
