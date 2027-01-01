import Continuum.IntervalRows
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

structure Table (M C D E F : Z) (κ η σ : UniversalDet.Ord) : Prop where
  model : ModelsZFC M
  club : Omega.Club M κ C
  alphabet : η.toZFSet ∈ M
  length : σ.toZFSet ∈ M
  enum : E ∈ M
  covers : Approx.Surjects σ.toZFSet (Positions M η.toZFSet) E
  inj : Collapse.One σ.toZFSet E
  stack : Stack M κ.toZFSet (Order.succ σ).toZFSet C D F

theorem table_exists (m : ModelsZFC M) (e : Δ ∈ M) (b : Omega.Big M κ)
    (c : Omega.Club M κ C) (s : Collapse.Size M (Positions M Δ) σ) (l : σ < κ) :
    ∃ D E F, Table M C D E F κ η σ := by
  obtain ⟨E,v,r,u⟩ := s.bijection m (positions_in m.1 e) ⟨_,position m.1 e []⟩
  obtain ⟨D,F,w⟩ := stack m b c ((b.limit m.1).succ_lt l)
    ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.lt_succ σ)⟩
  exact ⟨_,_,_,m,c,e,s.mem,v,r,u,w⟩

def Bin (S T C D E F n P a b : Z) :=
  a ∈ C ∧ b ∈ C ∧ ∃ R ∈ D, pair n R ∈ F ∧ ∃ i ∈ S, pair i P ∈ E ∧
    ∃ j ∈ T, Succ i j ∧ pair i a ∈ R ∧ pair j b ∈ R

def Inside (a b x : Z) := (x = a ∨ a ∈ x) ∧ x ∈ b

theorem bin_code (s t c d e f n p a b : ι) : Expressible (fun _ v =>
    Bin (v s) (v t) (v c) (v d) (v e) (v f) (v n) (v p) (v a) (v b)) := by
  unfold Bin Succ; firstOrder

variable (d : Table M C D E F κ η σ)
local notation "Bin₀" => Bin Σ₀ S₀ C D E F
include d

theorem Table.total (v : P ∈ Positions M Δ) (n : ℕ) : ∃ a b, Bin₀ (natZ n) P a b := by
  obtain ⟨i,i',p⟩ := d.covers.2 _ v
  obtain ⟨α,l,rfl⟩ := Ordinal.mem_toZFSet_iff.mp i'
  obtain ⟨R,r,w⟩ := (isFunc_iff.mp d.stack.fn).2.2 _ (natZ_in_omega n)
  have t := (isFunc_iff.mp (d.stack.rows _ r).1).2.2
  obtain ⟨a,a',u⟩ := t _ (sub (Order.le_succ σ) i')
  have j := Ordinal.toZFSet_mem_toZFSet_iff.mpr (Order.succ_lt_succ l)
  obtain ⟨b,b',z⟩ := t _ j
  refine ⟨_,_,a',b',R,r,w,_,i',p,_,j,?_,u,z⟩
  rw [Order.succ_eq_add_one,Ordinal.toZFSet_add_one]
  exact ⟨mem_insert_iff.mpr (.inl rfl),fun _ h => mem_insert_iff.mpr (.inr h),
    fun _ h => (mem_insert_iff.mp h).symm⟩

theorem Table.single (h : Bin₀ (natZ n₁) P a₁ b₁) (u : Bin₀ (natZ n₁) P a₂ b₂) : a₁ = a₂ := by
  obtain ⟨_,_,R,r,t,i,j,p,_,_,_,x,_⟩ := h
  obtain ⟨_,_,S,_,v,k,l,q,_,_,_,y,_⟩ := u
  obtain rfl := isFunc_unique d.stack.fn t v
  obtain rfl := d.inj _ j _ l _ p q
  exact isFunc_unique (d.stack.rows _ r).1 x y

theorem Table.ends (h : Bin₀ (natZ n₁) P a b) : a ∈ b := by
  obtain ⟨a',b',R,r,_,i,j,_,k,l,z,x,y⟩ := h
  exact (d.stack.rows _ r).2 _ (sub (Order.le_succ σ) j) _ l _ a' _ b' z.1 x y

theorem Table.before (l : n₁ < n₂) (h : Bin₀ (natZ n₁) P a₁ b₁)
    (u : Bin₀ (natZ n₂) Q a₂ b₂) : b₁ ∈ a₂ := by
  obtain ⟨_,b',R,r,t,_,_,_,_,j,_,_,x⟩ := h
  obtain ⟨a',_,S,s,v,_,k,_,_,_,_,y,_⟩ := u
  exact d.stack.lt _ _ l _ r _ s t v _ (sub (Order.le_succ σ) k) _ a' y _ j _ b' x

end
end CanonicalContinuum.Obstruction
