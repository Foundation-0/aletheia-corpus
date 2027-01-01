import Continuum.IntervalTable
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
variable (d : Table M C D E F κ η σ)
local notation "Bin₀" => Bin Σ₀ S₀ C D E F
local notation "P₁" => Positions M Δ
local notation "P₂" => fun n => posZ (prefixAt r₁ n)

theorem Inside.excludes (h : Inside a₁ b₁ z) (u : Inside a₂ b₂ z)
    (o : a₂.IsOrdinal) (v : b₁ = a₂ ∨ b₁ ∈ a₂) : False := by
  have w : z ∈ a₂ := v.elim (fun e => e ▸ h.2) (o.mem_trans h.2)
  exact u.1.elim (fun e => mem_irrefl _ (e ▸ w : a₂ ∈ a₂)) (mem_asymm w)

theorem row_separate (o : S.IsOrdinal) (p : T.IsOrdinal) (s : S ⊆ T)
    (r : Row T C R) (_v : i ∈ S) (w : j ∈ S) (l : i ∈ j) (k' : k ∈ T)
    (h : Succ i k) (x : a ∈ C) (y : b ∈ C) (g : pair k a ∈ R) (f : pair j b ∈ R) :
    a = b ∨ a ∈ b := by
  rcases (p.mem k').mem_trichotomous (o.mem w) with u|u|u
  · exact .inr (r.2 _ k' _ (s w) _ x _ y u g f)
  · subst k; exact .inl (isFunc_unique r.1 g f)
  rcases h.2.2 _ u with e|e
  · exact absurd l (mem_asymm e)
  subst j
  exact absurd l (mem_irrefl _)

include d
theorem Table.disjoint (h : Bin₀ (natZ n₁) P a₁ b₁) (u : Bin₀ (natZ n₂) Q a₂ b₂)
    (v : Inside a₁ b₁ z) (w : Inside a₂ b₂ z) : P = Q := by
  have o₁ := (isOrdinal_toZFSet κ).mem (d.club.sub h.1)
  have o₂ := (isOrdinal_toZFSet κ).mem (d.club.sub u.1)
  rcases lt_trichotomy n₁ n₂ with e|e|e
  · exact (v.excludes w o₂ (.inr (d.before e h u))).elim
  · subst n₂
    obtain ⟨x,y,R,r,t,i,i',p,k,k',c,f,g⟩ := h
    obtain ⟨x',y',S,_,t',j,j',q,l,l',c',a,b⟩ := u
    obtain rfl := isFunc_unique d.stack.fn t t'
    have o := isOrdinal_toZFSet σ
    rcases (o.mem i').mem_trichotomous (o.mem j') with l|l|l
    · exact (v.excludes w o₂ (row_separate o (isOrdinal_toZFSet _) (sub (Order.le_succ σ)) (d.stack.rows _ r) i' j' l k' c y x' g a)).elim
    · subst j; exact isFunc_unique d.covers.1 p q
    exact (w.excludes v o₁ (row_separate o (isOrdinal_toZFSet _) (sub (Order.le_succ σ)) (d.stack.rows _ r) j' i' l l' c' y' x b f)).elim
  exact (w.excludes v o₁ (.inr (d.before e u h))).elim

end
end CanonicalContinuum.Obstruction
