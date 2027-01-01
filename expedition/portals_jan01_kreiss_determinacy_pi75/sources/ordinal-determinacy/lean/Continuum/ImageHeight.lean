import Continuum.ColorTransfer
namespace CanonicalContinuum.Stationary
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open CanonicalContinuum.Coding CanonicalContinuum.Matrix CanonicalContinuum.Geology
noncomputable section
variable {M N W V B P R Q S I K A X Y F G H D E L U J T O C f x y z t p q r s i j k a b : Z}
variable {α β δ : UniversalDet.Ord}

variable {κ η θ : UniversalDet.Ord}
local notation "V₁" => extension M G
open UniversalDet.Limit.Packing
local notation "Λ" => κ.toZFSet
open UniversalDet.Foundations
variable {f₁ f₂ : Z → Z}
open CanonicalContinuum.Intermediate CanonicalContinuum.Gap
variable {φ : Form (Fin 2)} {ι : Type} {γ ζ ξ : UniversalDet.Ord}
open UniversalDet.Foundations.Preserve
open CanonicalContinuum.Width
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet

local notation "M₀" => rankIn M θ
local notation "D₀" => rankIn M ζ
variable {μ ρ ν : UniversalDet.Ord}


def Long (M K : Z) := Limit.NoLast K ∧ ∀ X ∈ M, (∀ x ∈ X, x ∈ K) →
    Gap.Small M K X → ∃ t ∈ K, ∀ x ∈ X, x ∈ t

theorem image_tall (d : Images M N γ η θ ζ f₁) (l : Omega.Big M κ) (ht : κ < θ)
    (h : γ < κ) (j : Ordinal.omega0 < μ) (b : μ ≤ κ) : Tall M (f₁ Λ) μ := by
  have k := ranked l.card.1 ht
  have v := full_rank d.model.1 d.source.1
  have w := full_rank d.model.1 d.target
  have a := (regular_tall d.model l).down v.sub k
  have r : Long M₀ Λ := by
    refine ⟨a.limit,?_⟩
    intro X i s t
    obtain ⟨z,p,q⟩ := a.bound X i (fun _ y => s _ y) (small_iff.mp t)
    exact ⟨z,p,fun _ y => q y⟩
  have e : Expressible (fun V (p : Fin 1 → Z) => Long V (p 0)) := by
    unfold Long Limit.NoLast Gap.Small Approx.Surjects; firstOrder
  have t : Long D₀ (f₁ Λ) :=
    (e.transfer d.elem v.base.trans w.base.trans (fun _ => Λ) (fun _ => k)).mp r
  have o := maps_ordinal d.elem v.base.trans w.base.trans k (isOrdinal_toZFSet _)
  have u := d.elem.maps k
  have m := image_above d k h
  refine ⟨w.sub u,o,t.1,j,?_⟩
  intro X i s p
  have i' := w.closed u i s
  obtain ⟨z,z',q⟩ := small_iff.mpr (w.small (w.base.trans _ u m) i'
    (show Short M κ X from by
      obtain ⟨α,x,y⟩ := p
      exact ⟨α,x.trans_le b,y⟩))
  obtain ⟨y,y',r'⟩ := t.2 X i' (fun _ g => s g) ⟨z,o.mem_trans z' m,q⟩
  exact ⟨y,y',fun _ g => r' _ g⟩

end
end CanonicalContinuum.Stationary
