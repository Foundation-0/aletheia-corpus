import Continuum.BlockFirst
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

/-- One parameter for a ground. The size threshold may depend on the
source alphabet, and neither parameter depends on the particular list. -/
theorem obstruction (g : Geology.Ground M V) :
    ∃ β : UniversalDet.Ord, β.toZFSet ∈ V ∧ ∀ η : UniversalDet.Ord, η.toZFSet ∈ V →
      ∃ α : UniversalDet.Ord, α.toZFSet ∈ V ∧ ∀ κ > α, Omega.Big V κ →
      ∀ x : Play (Letter η.toZFSet), playZ x ∈ V → playZ x ∉ M →
        IsPayoff V κ.toZFSet (game V (rankIn V β) κ.toZFSet) ∧
        OD V (game V (rankIn V β) κ.toZFSet) ∧
        ¬ WinnerIn V κ.toZFSet (game V (rankIn V β) κ.toZFSet) := by
  have v := g.zfc
  obtain ⟨p,i,t⟩ := Gap.present g
  have eq : M = candidate V p := by
    ext x
    rw [candidate,mem_sep,t]
    exact ⟨fun j => ⟨g.sub j,j⟩,And.right⟩
  have a := (pass_iff v.1 i).mpr (eq ▸ g)
  let β := Order.succ p.rank
  have y := up v.1 (v.1.rankOrdinal i)
  have h : p ∈ rankIn V β := rankIn_iff.mpr ⟨i,Order.lt_succ _⟩
  obtain ⟨μ,u⟩ := pool v (v.1.rank_mem y) ⟨p,h⟩
  refine ⟨β,y,?_⟩
  intro η e
  have d := g.ordinal e
  obtain ⟨σ,s⟩ := Collapse.size_exists g.1 (positions_in g.1.1 d) ⟨_,position g.1.1 d []⟩
  refine ⟨_,max_mem u.big.card.1 (g.sub s.mem),?_⟩
  intro κ l k x j z
  obtain ⟨l₁,l₂⟩ := max_lt_iff.mp l
  obtain ⟨r,w⟩ := game_def v.1 k.card.1 y
  refine ⟨r,w,fun b => b.elim ?_ (u.no_second k l₁)⟩
  rw [eq] at z s
  exact u.no_first k l₁ h a e s l₂ j z

def Often (V : Z) := ∀ α : UniversalDet.Ord, α.toZFSet ∈ V →
  ∃ κ > α, Omega.Big V κ ∧ ∀ A, IsPayoff V κ.toZFSet A → OD V A → WinnerIn V κ.toZFSet A

theorem often (m : ModelsZFC V) (u : UniversalOD V) : Often V := by
  intro α l
  have t := max_mem l m.1.omega_mem
  obtain ⟨κ,r⟩ := next_exists m.1 t
  obtain ⟨p,w⟩ := max_lt_iff.mp (r.above m.1 t)
  exact ⟨κ,p,⟨r.initial m.1 t,w,r.regular m.1 t (le_max_right _ _) (history m t)⟩,
    u κ r.mem (Ordinal.omega0_pos.trans w)⟩

theorem old_play (g : Geology.Ground M V) (u : Often V) (e : Δ ∈ V)
    (h : playZ r₁ ∈ V) : playZ r₁ ∈ M := by
  by_contra z
  obtain ⟨_,_,x⟩ := obstruction g
  obtain ⟨α,a,t⟩ := x η e
  obtain ⟨κ,l,k,d⟩ := u α a
  obtain ⟨p,q,w⟩ := t κ l k r₁ h z
  exact w (d _ p q)

theorem equal_lists (g : Geology.Ground M V) (u : Often V) (e : Δ ∈ V) :
    sequences M Δ = sequences V Δ := by
  ext x
  constructor
  · intro t
    obtain ⟨r,rfl⟩ := isFunc_iff_play.mp (mem_sep.mp t).2
    exact all_sequences r (g.sub (mem_inter.mp (mem_sep.mp t).1).2)
  intro t
  obtain ⟨r,rfl⟩ := isFunc_iff_play.mp (mem_sep.mp t).2
  exact all_sequences r (old_play g u e (mem_inter.mp (mem_sep.mp t).1).2)

theorem no_new_sequences (m : ModelsZFC V) (u : UniversalOD V) :
    ∀ M, Geology.Ground M V → ∀ η : UniversalDet.Ord, η.toZFSet ∈ V →
      sequences M η.toZFSet = sequences V η.toZFSet :=
  fun _ g _ e => equal_lists g (often m u) e

end
end CanonicalContinuum.Obstruction
