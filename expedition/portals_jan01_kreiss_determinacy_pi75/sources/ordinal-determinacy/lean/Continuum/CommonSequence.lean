import Continuum.SharedClub
import UniversalDet.ResponseClub
import UniversalDet.ClubEnumerate
namespace CanonicalContinuum.Obstruction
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

open CanonicalContinuum.Stationary
variable {ξ₁ σ τ : UniversalDet.Ord}
local notation "Σ₀" => σ.toZFSet
local notation "Π₀" => ρ.toZFSet
local notation "Ω₀" => ξ₁.toZFSet
open CanonicalContinuum.Definition
variable {Ξ : Z → Prop}
open CanonicalContinuum.Validation UniversalDet.Companion
open UniversalDet.Search.Code.Small
variable {σ₁ σ₂ : Strategy (Letter K)} {U₁ : Z}

open UniversalDet.ClubGame
variable {x₁ x₂ : Play (Letter K)}


theorem rigid (d : Cone.Listing M K C f₁) (e : Cone.Listing N K C f₂) (h : i ∈ K) :
    f₁ i = f₂ i := by
  induction i using ZFSet.inductionOn with
  | _ i ih =>
    rcases (d.ord.mem (d.mem h)).mem_trichotomous (d.ord.mem (e.mem h)) with t|t|t
    · obtain ⟨j,w,r⟩ := e.onto _ (d.maps _ h)
      rw [r] at t
      have a := (e.lt w h).mp t
      rw [← ih _ a w] at r
      exact (mem_irrefl _ (r ▸ d.inc _ w _ h a : f₁ j ∈ f₁ j)).elim
    · exact t
    obtain ⟨j,w,r⟩ := d.onto _ (e.maps _ h)
    rw [r] at t
    have a := (d.lt w h).mp t
    rw [ih _ a w] at r
    exact (mem_irrefl _ (r ▸ e.inc _ w _ h a : f₂ j ∈ f₂ j)).elim

def Increasing (x : Play (Letter K)) := ∀ i j : ℕ, i < j → (x i).val ∈ (x j).val

theorem Pool.sequence (d : Pool V J μ) (b : Omega.Big V κ) (l : μ < κ)
    (h : C ∈ V) (c : Omega.Closed Λ C) :
    ∃ x : Play (Letter Λ), playZ x ∈ core V J ∧ Increasing x ∧ ∀ n, (x n).val ∈ C := by
  obtain ⟨D,a,z,s⟩ := d.club b l h c
  obtain ⟨y,q⟩ := core_iff.mp a
  obtain ⟨g,t⟩ := Cone.listing d.model b ((Omega.closed_iff y).mp z)
  have w (n : ℕ) := sub b.uncountable.le (natZ_in_omega n)
  let x : Play (Letter Λ) := fun n => ⟨g (natZ n),t.mem (w n)⟩
  have r : playZ x = graphOn omegaZ g := by
    ext j
    constructor
    · intro i
      obtain ⟨n,rfl⟩ := mem_range.mp i
      exact pair_graphOn.mpr ⟨natZ_in_omega n,rfl⟩
    intro i
    obtain ⟨a,u,rfl⟩ := mem_graphOn.mp i
    obtain ⟨n,rfl⟩ := omegaZ_cases u
    exact mem_range.mpr ⟨n,rfl⟩
  refine ⟨x,?_,fun i j a => t.inc _ (w i) _ (w j) (natZ_lt.mpr a),
    fun n => s (t.maps _ (w n))⟩
  rw [r]
  refine core_iff.mpr ⟨d.model.1.restrictGraph t.graph d.model.1.omega_mem (sub b.uncountable.le),?_⟩
  intro p i j
  have u := d.width _ i j
  have k := u.ground.ordinal b.card.1
  obtain ⟨f,v⟩ := Cone.listing u.1 (big_down u.ground.sub k b) ((Omega.closed_iff (q _ i j)).mp z)
  have eq : graphOn omegaZ g = graphOn omegaZ f := by
    ext x
    constructor
    · intro y
      obtain ⟨i,i',rfl⟩ := mem_graphOn.mp y
      exact pair_graphOn.mpr ⟨i',rigid t v (sub b.uncountable.le i')⟩
    intro y
    obtain ⟨i,i',rfl⟩ := mem_graphOn.mp y
    exact pair_graphOn.mpr ⟨i',rigid v t (sub b.uncountable.le i')⟩
  rw [eq]
  exact u.1.1.restrictGraph v.graph u.1.1.omega_mem (sub b.uncountable.le)

end
end CanonicalContinuum.Obstruction
