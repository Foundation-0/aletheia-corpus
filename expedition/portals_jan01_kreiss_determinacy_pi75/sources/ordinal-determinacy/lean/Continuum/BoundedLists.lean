import Continuum.ObstructionConsequences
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

open CanonicalContinuum.Stationary hiding turn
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

local notation "Τ₀" => τ.toZFSet
variable {s₁ : Strategy (Letter κ.toZFSet)} {r₁ : Play (Letter η.toZFSet)}
local notation "S₀" => Ordinal.toZFSet (Order.succ σ)
variable {n₁ n₂ : ℕ} {a₁ a₂ b₁ b₂ : Z}

def BoundedLists (M V K : Z) := ∀ F ∈ V, IsFunc omegaZ K F → F ∈ M

theorem short_lists (m : ModelsZFC M) (v : ModelsZF V) (s : M ⊆ V) (_k : Λ ∈ M)
    (a : BoundedLists M V Λ) (y : Y ∈ M) (w : Short M κ Y) (h : F ∈ V)
    (p : IsFunc omegaZ Y F) : F ∈ M := by
  obtain ⟨b,b',_⟩ := (isFunc_iff.mp p).2.2 _ (natZ_in_omega 0)
  have n : Y.Nonempty := ⟨b,b'⟩
  obtain ⟨η,d⟩ := Collapse.size_exists m y n
  have l : η < κ := by
    obtain ⟨α,t,w,f,g,r⟩ := w
    exact lt_of_le_of_lt (le_of_not_gt (fun j => d.least _ j ⟨_,f,isFunc_unique g,r⟩)) t
  obtain ⟨E,f,q,t⟩ := d.bijection m y n
  obtain ⟨H,j,r,z⟩ := reverse_map m.1 d.mem y f q t
  let L := compose omegaZ Y η.toZFSet F H
  have i : L ∈ V := v.compose_mem v.omega_mem (s y) (s d.mem) h (s j)
  have e : IsFunc omegaZ η.toZFSet L := compose_function p r
  have u : L ∈ M := a _ i ⟨fun _ i => prod_sub (fun _ j => j) (sub l.le) (e.1 i),e.2⟩
  have c := compose_function e q.1
  suffices F = compose omegaZ η.toZFSet Y L E by
    rw [this]; exact m.1.compose_mem m.1.omega_mem d.mem y u f
  refine Match.agree p c (isFunc_unique c) ?_ (fun _ i => i)
  intro x i
  obtain ⟨o,b,y,j,rfl⟩ := mem_prod.mp (p.1 i)
  obtain ⟨s',a',t'⟩ := q.2 y j
  exact pair_mem_compose.mpr ⟨b,j,s',a',
    pair_mem_compose.mpr ⟨b,a',y,j,i,z _ j _ a' t'⟩,t'⟩

theorem bounded_iff (m : ModelsZFC M) (v : ModelsZF V) (s : M ⊆ V) (k : Λ ∈ M)
    (l : Ordinal.omega0 < κ) (c : Gap.Cover M V κ) : BoundedLists M V Λ ↔ OldPlays M V := by
  constructor
  · intro t Y y x h
    have p := play_isFunc x
    obtain ⟨j,u⟩ := Recovery.observed v v.omega_mem (s y) h (isFunc_unique p)
    have d := higher ((lists_iff v v.omega_mem j).mp u) (Order.succ_le_iff.mpr l)
    obtain ⟨X,a,b,_,w⟩ := c Y y _ j sep_subset d
    refine short_lists m v s k t a w h ⟨?_,p.2⟩
    intro z i
    obtain ⟨n,n',y,y',rfl⟩ := mem_prod.mp (p.1 i)
    exact pair_mem_prod.mpr ⟨n',b (mem_sep.mpr ⟨y',_,n',i⟩)⟩
  intro t F h f
  obtain ⟨x,rfl⟩ := isFunc_iff_play.mp f
  exact t _ k x h

end
end CanonicalContinuum.Obstruction
