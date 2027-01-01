import Continuum.ListCone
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

def Query (V β K F : Z) :=
  ∃ w ∈ V, Seed.Omega w ∧ ∃ o ∈ w, (∀ y ∈ o, ¬ y = y) ∧
    ∃ J ∈ V, Limit.Hierarchy.Value V β J ∧ IsFunc w K F ∧ Detect V w o J K F

theorem query_code (i j k : ι) :
    Expressible (fun V v => Query V (v i) (v j) (v k)) := by
  unfold Query
  apply Expressible.bound
  apply Expressible.conj (Seed.omega_code _)
  apply Expressible.bounded
  apply Expressible.conj
  · firstOrder
  apply Expressible.bound
  apply Expressible.conj (Limit.Hierarchy.code_value _ _)
  apply Expressible.conj
  · firstOrder
  apply detect_code

theorem zero_test : (∀ y ∈ x, ¬ y = y) ↔ x = natZ 0 := by
  have e : natZ 0 = ∅ := by simp [natZ]
  rw [e]
  constructor
  · intro h
    ext z
    exact iff_of_false (fun i => h z i rfl) (notMem_empty _)
  intro h y t
  rw [h] at t
  exact absurd t (notMem_empty _)

theorem uniform_game :
    ∃ φ : Form (Fin 3), ∀ V, ModelsZF V → ∀ β : UniversalDet.Ord, β.toZFSet ∈ V →
      ∀ κ : UniversalDet.Ord, κ.toZFSet ∈ V → ∀ F ∈ V,
        Holds V φ ![β.toZFSet,κ.toZFSet,F] ↔ F ∈ game V (rankIn V β) κ.toZFSet := by
  obtain ⟨φ,h⟩ := query_code (0 : Fin 3) 1 2
  refine ⟨φ,?_⟩
  intro V m β l κ k F f
  refine (h V m.trans (fun _ => False) ![β.toZFSet,κ.toZFSet,F]
    (by intro j; fin_cases j; exact l; exact k; exact f)).trans ?_
  constructor
  · rintro ⟨w,_,e,o,_,a,J,v,t,u,p⟩
    obtain rfl := Seed.omega_iff.mp e
    obtain rfl := zero_test.mp a
    obtain rfl := (Limit.Hierarchy.value_iff m l v).mp t
    exact mem_sep.mpr ⟨mem_sep.mpr ⟨mem_inter.mpr ⟨mem_powerset.mpr u.1,f⟩,u⟩,p⟩
  intro y
  exact ⟨_,m.omega_mem,Seed.omega_iff.mpr rfl,_,natZ_in_omega 0,zero_test.mpr rfl,
    _,m.rank_mem l,(Limit.Hierarchy.value_iff m l (m.rank_mem l)).mpr rfl,
    (mem_sep.mp (mem_sep.mp y).1).2,(mem_sep.mp y).2⟩

theorem game_iff (m : ModelsZF V) (i : playZ x₁ ∈ V) :
    playZ x₁ ∈ game V J K ↔
      (∃ n, turn n = .second ∧ ¬ Good x₁ n ∧ ∀ j < n, Good x₁ j) ∨
      Increasing x₁ ∧ ∃ y : Play (Letter K), playZ y ∈ core V J ∧
        ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ j, y j = x₁ (f j) := by
  rw [game,mem_sep,and_iff_right (all_sequences x₁ i)]
  apply or_congr
  · constructor
    · rintro ⟨k,l,t,u,h⟩
      obtain ⟨n,rfl⟩ := omegaZ_cases l
      exact ⟨n,(right_iff m _).mp t,fun e => u ((sound_iff n).mpr e),
        fun j l => (sound_iff j).mp (h _ (natZ_lt.mpr l))⟩
    rintro ⟨n,t,u,h⟩
    refine ⟨_,natZ_in_omega n,(right_iff m n).mpr t,fun a => u ((sound_iff n).mp a),?_⟩
    intro j l
    obtain ⟨s,p,rfl⟩ := natZ_cases l
    exact (sound_iff s).mpr (h s p)
  rw [legal_iff]
  apply and_congr_right
  intro t
  constructor
  · rintro ⟨G,p,g,a⟩
    obtain ⟨y,rfl⟩ := isFunc_iff_play.mp a.1
    exact ⟨y,mem_sep.mpr ⟨p,g⟩,(subsequence_iff t).mp a⟩
  rintro ⟨y,v,w⟩
  exact ⟨_,(mem_sep.mp v).1,(mem_sep.mp v).2,(subsequence_iff t).mpr w⟩

end
end CanonicalContinuum.Obstruction
