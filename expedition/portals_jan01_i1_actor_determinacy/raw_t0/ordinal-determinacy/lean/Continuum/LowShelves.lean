import Continuum.LowLibrary
namespace CanonicalContinuum.Low
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)

open UniversalDet.Foundations UniversalDet.Successor UniversalDet.Search.Code.Small
open UniversalDet.Comparison.Hull UniversalDet.Foundations.Construct
variable {n : ℕ} {w₀ Z₀ : Z}
variable {ℓ ℓ₀ ℓ₁ : Language} {ξ θ : Form (Fin 2)}
local notation "RD" => rankIn M ε
local notation "RJ" => rankIn J ε
def NamesRank (ξ : Form (Fin 2)) :=
  ∀ J, ModelsZF J → ∀ η : UniversalDet.Ord, η.toZFSet ∈ J → ∀ X ∈ J,
    Holds J ξ ![η.toZFSet,X] ↔ X = rankIn J η

theorem names_rank : ∃ ξ, NamesRank ξ := by
  obtain ⟨ξ,t⟩ := Limit.Hierarchy.code_value (0 : Fin 2) 1
  refine ⟨ξ,?_⟩
  intro J m η i X x
  exact (t J m.trans (fun _ => False) ![η.toZFSet,X]
    (by intro j; fin_cases j; exact i; exact x)).trans (Limit.Hierarchy.value_iff m i x)

def Shelf (ℓ : Language) (ξ : Form (Fin 2)) (H d X : Z) :=
  Holds H ℓ.inside (fun _ => X) ∧ Holds H (ℓ.restrict ξ) ![d,X]

theorem shelf_code (ℓ : Language) (ξ : Form (Fin 2)) (d x : ι) :
    Expressible (fun H v => Shelf ℓ ξ H (v d) (v x)) :=
  (pure_expr ℓ.inside (fun _ => x)).conj (holds_binary _ _ _)

namespace Library
variable (v₀ : Library H M V J α τ ε ℓ₀ ℓ)
include v₀

theorem shelf (e : NamesRank ξ) (l : η < ε) (x : X ∈ H) :
    Shelf ℓ ξ H Δ X ↔ X = rankIn J η := by
  rw [Shelf,v₀.current.inside _ x]
  have i := v₀.win.ordinal l
  constructor
  · rintro ⟨k,p⟩
    have b := (restrict_description v₀.old v₀.cut).sub k
    exact (e _ v₀.model η (v₀.height l) _ (rankIn_iff.mp k).1).mp ((v₀.evaluate ξ i b).mp p)
  rintro rfl
  exact ⟨v₀.in_j l,(v₀.evaluate ξ i (v₀.has_rank l)).mpr
    ((e _ v₀.model η (v₀.height l) _ (rankIn_iff.mp (v₀.in_j l)).1).mpr rfl)⟩

theorem lists (k : τ < ε) (x : X ∈ RD) (y : Y ∈ H) :
    Long.ListsTest H τ.toZFSet X Y ↔ Y = Long.lists RD τ.toZFSet X := by
  have v := v₀.win
  have z := v.ordinal k
  have a := v.old
  change Positions.Functions H τ.toZFSet X Y ↔ _
  rw [v.sides.functions z x y,Positions.Shared.functions v.lists v.lists.width
    (fun _ h => h) (a.sub x)]
  unfold Long.lists
  rw [a.power (a.base.product z x)]

end Library

theorem lists_base (b : Bridge D H V) (x : X ∈ D) (y : Y ∈ D) (t : T ∈ H) :
    Long.BaseTest H X Y T ↔ T = Long.base X Y := by
  constructor
  · intro k
    ext z
    exact ⟨fun h => Long.in_base.mpr ((k _ (b.trans _ t h)).mp h),
      fun h => (k _ (b.trans _ (b.up (Long.base_mem b.inner x y)) h)).mpr (Long.in_base.mp h)⟩
  rintro rfl z _
  exact Long.in_base

end
end CanonicalContinuum.Low
