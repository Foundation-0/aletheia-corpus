import Continuum.ReadList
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
local notation "P₂" => (fun n => posZ (prefixAt r₁ n))
variable {y₁ x₃ x₄ : Play (Letter κ.toZFSet)}

include d
theorem Table.challenge (h : ∀ a ∈ C, Supremum.Preserves s₁ a)
    (r : ∀ n : ℕ, ∃ b, Bin₀ (natZ n) (P₂ n) (x₃ n).val b)
    (i : Follows .first s₁ y₁) (j : Follows .second (enumerator x₃) y₁) :
    (∀ n, turn n = .second → Good y₁ n) ∧
    (Increasing y₁ → Traces Σ₀ S₀ C D E F r₁ y₁) := by
  have above (n : ℕ) : ∀ k < 2*n+1, (y₁ k).val ∈ (x₃ n).val := by
    obtain ⟨b,t⟩ := r n
    apply shield i (h _ t.1)
    intro k l v
    have a : turn k = .second := by cases e : turn k; exact absurd e v; rfl
    rw [scripted j _ a]
    have z := turn_index a
    simp only [playerIndex] at z
    obtain ⟨c,w⟩ := r (k/2)
    exact ((isOrdinal_toZFSet κ).mem (x₃ n).property).mem_trans (d.ends w)
      (d.before (by omega) w t)
  have move (n : ℕ) : y₁ (2*n+1) = x₃ n := by
    rw [scripted j (2*n+1) (player_turn .second n)]
    congr 1
    omega
  constructor
  · intro k a
    unfold Good
    rw [turn_index a]
    change ∀ l < 2*(k/2)+1, (y₁ l).val ∈ (y₁ (2*(k/2)+1)).val
    rw [move]
    exact above _
  intro inc
  constructor
  · intro a z
    apply shield i (h _ z) (n := 1) _ 0 (by decide)
    intro k l v
    have e : k = 0 := by omega
    subst k
    exact absurd rfl v
  intro k l
  let n := (k-1)/2
  obtain ⟨b,w⟩ := r n
  have u := d.ends w
  refine ⟨_,_,w,?_⟩
  rcases show k = 2*n+1 ∨ k = 2*n+2 by dsimp [n]; omega with e|e
  · rw [e,move]
    exact ⟨.inl rfl,u⟩
  have v : (x₃ n).val ∈ (y₁ k).val := by
    rw [← move]
    exact inc _ _ (by omega)
  refine ⟨.inr v,?_⟩
  have a : turn k = .first := by rw [e]; exact player_turn .first (n+1)
  rw [i _ a]
  apply h _ w.2.1
  intro x p
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp p
  have j' := j.isLt
  by_cases m : j.val = 2*n+1
  · change (y₁ j.val).val ∈ b
    rw [m,move]; exact u
  exact ((isOrdinal_toZFSet κ).mem (d.club.sub w.2.1)).mem_trans (above n _ (by omega)) u

omit d in
theorem Pool.no_first (v : Pool V J μ) (b : Omega.Big V κ) (l : μ < κ)
    (j : p ∈ J) (a : Pass V p) (e : Δ ∈ V)
    (s : Collapse.Size (candidate V p) (Positions (candidate V p) Δ) σ)
    (z : σ < κ) (g : playZ r₁ ∈ V) (new : playZ r₁ ∉ candidate V p) :
    ¬ Wins V Λ (game V J Λ) .first := by
  rintro ⟨s₁,hs,w⟩
  obtain ⟨C,c,h⟩ := response v.model b hs
  obtain ⟨L,t,o,q⟩ := v.club b l c.mem ((Omega.closed_iff c.mem).mpr c)
  have f := (v.width p j a).ground
  have k := f.ordinal b.card.1
  have r := (core_iff.mp t).2 p j a
  obtain ⟨D,E,F,d⟩ := table_exists f.1 (f.ordinal e) (big_down f.sub k b) ((Omega.closed_iff r).mp o) s z
  obtain ⟨x,u,i⟩ := d.script v.model.1 f.sub g
  have y := Match.internal v.model.1 b.card.1 hs (enum_mem v.model.1 b.card.1 x u)
  obtain ⟨t₁,t₂⟩ := d.challenge (fun _ z => h _ (q z)) i
    (against_first s₁ (enumerator x)) (against_second _ _)
  obtain ⟨h₁,y₁,h₂,f,l',e'⟩ := if_second_good v.model.1 t₁ (w _ y (against_first _ _))
  exact new (d.extract k (t₂ h₁) ((core_iff.mp h₂).2 p j a) l' e')

end
end CanonicalContinuum.Obstruction
