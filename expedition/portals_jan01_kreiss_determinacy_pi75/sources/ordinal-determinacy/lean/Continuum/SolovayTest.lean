import Continuum.RangeTest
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

theorem row_image (d : Images M N γ η θ ζ f₁) (k : Λ ∈ M₀)
    (v : Scale M Λ K f₁) (h : R ∈ M₀) (u : UniqueValues R) (p : a ∈ Λ) (w : z ∈ K) :
    pair (f₁ a) z ∈ f₁ R ↔ ∃ y ∈ Λ, pair a y ∈ R ∧ f₁ y = z := by
  have s := d.source.1
  have t := d.target
  have a' := s.trans _ k p
  have q := maps_ordinal d.elem s.trans t.trans k (isOrdinal_toZFSet _)
  obtain ⟨i,j,l⟩ := v.high _ w
  have z' := q.mem_trans l ((d.elem.mem (s.trans _ k j) k).mp j)
  constructor
  · intro b
    have e : Expressible (fun _ (r : Fin 3 → Z) =>
        ∃ y ∈ r 0, pair (r 1) y ∈ r 2) := by firstOrder
    have m : InModel M₀ ![Λ,a,R] := by intro x; fin_cases x; exact k; exact a'; exact h
    obtain ⟨y,y',o⟩ := (e.transfer d.elem s.trans t.trans _ m).mpr ⟨z,z',b⟩
    have c : Expressible (fun _ (r : Fin 4 → Z) =>
        ∀ v ∈ r 0, pair (r 1) v ∈ r 2 → r 3 = v) := by firstOrder
    have n : InModel M₀ ![Λ,a,R,y] := by
      intro x; fin_cases x; exact k; exact a'; exact h; exact s.trans _ k y'
    exact ⟨y,y',o,(c.transfer d.elem s.trans t.trans _ n).mp (fun _ _ j => u o j) z z' b⟩
  rintro ⟨y,_,o,rfl⟩
  exact d.elem.entry s.trans t.trans h o

theorem image_colors (d : Images M N γ η θ ζ f₁) (l : Omega.Big M κ)
    (ht : κ < θ) (v : Scale M Λ K f₁) (h : R ∈ M) (s : R ⊆ prod Λ Λ) (u : UniqueValues R) :
    ∀ z, z ∈ colors M K (f₁ R) ↔ ∃ y ∈ colors M Λ R, f₁ y = z := by
  have k := ranked l.card.1 ht
  have j := (full_rank d.model.1 d.source.1).closed (d.source.1.product k k) h s
  intro z
  have t := v.test (S := f₁ R) (R := R) d.model l
    (fun _ p _ w => row_image d k v j u p w) (z := z)
  constructor
  · intro r
    exact (t (mem_sep.mp r).1).mp (mem_sep.mp r).2
  intro r
  have p : z ∈ K := by
    obtain ⟨y,i,rfl⟩ := r
    exact v.into _ (mem_sep.mp i).1
  exact mem_sep.mpr ⟨p,(t p).mpr r⟩
end
end CanonicalContinuum.Stationary
