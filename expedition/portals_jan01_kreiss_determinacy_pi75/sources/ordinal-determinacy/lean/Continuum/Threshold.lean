import Continuum.OrdinalCode
namespace CanonicalContinuum.Recovery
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

/-- A single bound, chosen inside the first ground before the forcing
or the competing ground has been chosen. -/
def Threshold (M : Z) (β : UniversalDet.Ord) :=
  β.toZFSet ∈ M ∧ ∀ V N, Geology.Ground M V → Geology.Ground N V →
    Keeps M V → Keeps N V → space M β.toZFSet ∈ N → M ⊆ N

theorem Threshold.lift (a : Threshold M α) (b : β.toZFSet ∈ M) (t : α ≤ β) :
    Threshold M β := by
  refine ⟨b,?_⟩
  intro V N r w e z h
  apply a.2 V N r w e z
  have y := w.ordinal (r.sub a.1)
  have eq : space M A₀ = (space M β.toZFSet) ∩ space N A₀ := by
    ext x
    rw [mem_inter,in_space,in_space,in_space]
    constructor
    · rintro ⟨p,q⟩
      have v : x ⊆ β.toZFSet := fun _ j => sub t (p j)
      exact ⟨⟨v,q⟩,p,w.1.1.trans _ h (in_space.mpr ⟨v,q⟩)⟩
    exact fun v => ⟨v.2.1,v.1.2⟩
  rw [eq]
  exact w.1.1.intersection h (w.1.1.power _ y)

theorem threshold (m : ModelsZFC M) (large : UnboundedExtendibles M) :
    ∃ β, Threshold M β := by
  obtain ⟨γ,η,a⟩ := choose_wide m large
  have k := a.2.1.card.1
  obtain ⟨ρ,v⟩ := next_exists m.1 k
  obtain ⟨δ,d⟩ := next_exists m.1 v.mem
  obtain ⟨τ,t,U,h,s,w⟩ := dictionary m d.mem
  have b := max_mem t d.mem
  have sub' : U ⊆ prod (max τ δ).toZFSet (max τ δ).toZFSet :=
    fun _ x => prod_sub (sub (le_max_left _ _)) (sub (le_max_right _ _)) (s x)
  obtain ⟨β,y,Y,o,z,back⟩ := square_code m.1 b h sub'
  refine ⟨β,y,?_⟩
  intro V N r q e f p
  have c : Aligned M N η.toZFSet :=
    ⟨m,q.1,fun _ i => q.ordinal (r.sub i),slaloms r q e f large a⟩
  have u := back N q.1.1 (c.ord _ b) (q.1.1.trans _ p (in_space.mpr ⟨z,o⟩))
  apply by_ordinals m q.1 c.ord
  intro α l X x' j
  exact c.recover k a.2.1.uncountable.le v d t h u w (max_mem l d.mem)
    (le_max_right _ _) x' (fun _ i => sub (le_max_left _ _) (j i))

end
end CanonicalContinuum.Recovery
