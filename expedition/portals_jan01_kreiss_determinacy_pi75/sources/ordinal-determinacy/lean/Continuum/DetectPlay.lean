import Continuum.NewListGame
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


def Good (x : Play (Letter K)) (n : ℕ) := ∀ j < n, (x j).val ∈ (x n).val

theorem sound_iff (n : ℕ) : SoundAt K (playZ x₁) (natZ n) ↔ Good x₁ n := by
  constructor
  · intro h j l
    exact h _ (natZ_lt.mpr l) _ (x₁ j).property _ (x₁ n).property
      ((seqZ_apply _ _ _).mpr rfl) ((seqZ_apply _ _ _).mpr rfl)
  intro h i t x _ y _ a b
  obtain ⟨j,l,rfl⟩ := natZ_cases t
  obtain rfl := (seqZ_apply _ _ _).mp a
  obtain rfl := (seqZ_apply _ _ _).mp b
  exact h _ l

theorem right_iff (m : ModelsZF V) (n : ℕ) :
    RightTurn V omegaZ (natZ 0) (natZ n) ↔ turn n = .second := by
  constructor
  · rintro ⟨j,t,z,_,u,v⟩
    obtain ⟨k,rfl⟩ := omegaZ_cases t
    obtain rfl := (doubling_iff m k _).mp u
    obtain rfl := natZ_inj.mp ((succ_iff _ _).mp v)
    exact player_turn .second k
  intro h
  exact ⟨_,natZ_in_omega (n/2),_,natZ_in_omega (2*(n/2)),
    (doubling_iff m _ _).mpr rfl,(succ_iff _ _).mpr (congrArg natZ (turn_index h).symm)⟩

theorem legal_iff :
    (∀ i ∈ omegaZ, SoundAt K (playZ x₁) i) ↔ Increasing x₁ := by
  constructor
  · exact fun h i j t => (sound_iff j).mp (h _ (natZ_in_omega j)) i t
  intro h i z
  obtain ⟨n,rfl⟩ := omegaZ_cases z
  exact (sound_iff n).mpr fun j t => h j n t

theorem subsequence_iff (h : Increasing x₁) :
    Part omegaZ K (playZ x₁) (playZ x₂) ↔
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i, x₂ i = x₁ (f i) := by
  constructor
  · rintro ⟨_,g,u⟩
    have d (n : ℕ) : ∃ k, x₂ n = x₁ k := by
      obtain ⟨j,z,t⟩ := u _ (natZ_in_omega n) _ (x₂ n).property ((seqZ_apply _ _ _).mpr rfl)
      obtain ⟨k,rfl⟩ := omegaZ_cases z
      exact ⟨k,Subtype.ext ((seqZ_apply _ _ _).mp t).symm⟩
    choose f e using d
    refine ⟨f,?_,e⟩
    intro i j l
    have t := legal_iff.mp g i j l
    rw [e i,e j] at t
    rcases lt_trichotomy (f i) (f j) with a|a|a
    · exact a
    · rw [a] at t
      exact absurd t (mem_irrefl _)
    exact absurd t (mem_asymm (h _ _ a))
  rintro ⟨f,d,e⟩
  refine ⟨play_isFunc x₂,legal_iff.mpr (fun i j l => by rw [e i,e j]; exact h _ _ (d l)),?_⟩
  intro i v x _ u
  obtain ⟨j,rfl⟩ := omegaZ_cases v
  obtain rfl := (seqZ_apply _ _ _).mp u
  rw [e j]
  exact ⟨_,natZ_in_omega (f j),(seqZ_apply _ _ _).mpr rfl⟩

theorem if_first_good (m : ModelsZF V) (u : playZ x₁ ∈ V)
    (g : ∀ n, turn n = .first → Good x₁ n) (z : playZ x₂ ∈ core V J)
    (w : ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i, x₂ i = x₁ (f i)) : playZ x₁ ∈ game V J K := by
  classical
  refine mem_sep.mpr ⟨all_sequences x₁ u,?_⟩
  by_cases a : ∃ n, ¬Good x₁ n
  · have r : turn (Nat.find a) = .second := by
      cases h : turn (Nat.find a) with
      | second => rfl
      | first => exact absurd (g _ h) (Nat.find_spec a)
    refine .inl ⟨_,natZ_in_omega (Nat.find a),(right_iff m _).mpr r,
      fun t => Nat.find_spec a ((sound_iff _).mp t),?_⟩
    intro i l
    obtain ⟨n,b,rfl⟩ := natZ_cases l
    exact (sound_iff n).mpr (not_not.mp (Nat.find_min a b))
  have h : Increasing x₁ := fun i j l => not_not.mp (fun t => a ⟨j,t⟩) i l
  exact .inr ⟨legal_iff.mpr h,_,(mem_sep.mp z).1,(mem_sep.mp z).2,(subsequence_iff h).mpr w⟩

theorem if_second_good (m : ModelsZF V) (g : ∀ n, turn n = .second → Good x₁ n)
    (u : playZ x₁ ∈ game V J K) : Increasing x₁ ∧ ∃ y : Play (Letter K), playZ y ∈ core V J ∧
      ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ i, y i = x₁ (f i) := by
  rcases (mem_sep.mp u).2 with ⟨i,v,r,b,_⟩|⟨l,G,a,d,t⟩
  · obtain ⟨n,rfl⟩ := omegaZ_cases v
    exact absurd ((sound_iff n).mpr (g _ ((right_iff m n).mp r))) b
  obtain ⟨y,rfl⟩ := isFunc_iff_play.mp t.1
  exact ⟨legal_iff.mp l,y,mem_sep.mpr ⟨a,d⟩,(subsequence_iff (legal_iff.mp l)).mp t⟩

end
end CanonicalContinuum.Obstruction
