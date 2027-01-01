import Continuum.DisjointBoxes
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

def Instructions (L S T C D E F J K r : Z) :=
  filterPairs (prod omegaZ K) fun n a =>
    ∃ P ∈ J, IsFunc n L P ∧ (∀ z ∈ P, z ∈ r) ∧ ∃ b ∈ C, Bin S T C D E F n P a b

theorem history_subset (n : ℕ) : P₂ n ⊆ playZ r₁ := by
  intro z h
  obtain ⟨i,_,rfl⟩ := (Match.history_mem r₁ n _).mp h
  exact (seqZ_apply _ _ _).mpr rfl

include d
theorem Table.instructions (m : ModelsZF V) (s : M ⊆ V) (r : playZ r₁ ∈ V) :
    Instructions Δ Σ₀ S₀ C D E F P₁ C (playZ r₁) ∈ V := by
  let w := fun i : Fin 9 => some (some (some i))
  have e : Expressible (fun _ (v : Option (Option (Option (Fin 9))) → Z) =>
    ∃ P ∈ v (w 7), IsFunc (v (some none)) (v (w 0)) P ∧ (∀ z ∈ P, z ∈ v (w 8)) ∧
      ∃ b ∈ v (w 3), Bin (v (w 1)) (v (w 2)) (v (w 3)) (v (w 4)) (v (w 5)) (v (w 6))
        (v (some none)) P (v none) b) := by firstOrder
  have u : InModel V ![Δ,Σ₀,S₀,C,D,E,F,P₁,playZ r₁] := by
    intro i; fin_cases i
    · exact s d.alphabet
    · exact s d.length
    · exact s (up d.model.1 d.length)
    · exact s d.club.mem
    · exact s d.stack.inside
    · exact s d.enum
    · exact s d.stack.graph
    · exact s (positions_in d.model.1 d.alphabet)
    exact r
  have z := m.product m.omega_mem (s d.club.mem)
  obtain ⟨φ,g⟩ := e
  apply m.filter (m.product m.omega_mem (s d.club.mem)) _ _ u φ
  exact fun _ x _ y _ i => g _ m.trans (fun _ => False) _ (((u.cons (m.trans _ z i)).cons x).cons y)

theorem Table.script (m : ModelsZF V) (s : M ⊆ V) (r : playZ r₁ ∈ V) :
    ∃ x : Play (Letter Λ), playZ x ∈ V ∧
      ∀ n : ℕ, ∃ b, Bin₀ (natZ n) (P₂ n) (x n).val b := by
  have p (n : ℕ) := position d.model.1 d.alphabet (prefixAt r₁ n)
  choose a b h using fun n => d.total (p n) n
  let x : Play (Letter Λ) := fun n => ⟨a n,d.club.sub (h n).1⟩
  refine ⟨x,?_,fun n => ⟨_,h n⟩⟩
  suffices playZ x = Instructions Δ Σ₀ S₀ C D E F P₁ C (playZ r₁) by
    rw [this]; exact d.instructions m s r
  ext z
  constructor
  · intro i
    obtain ⟨n,rfl⟩ := mem_range.mp i
    exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨natZ_in_omega n,(h n).1⟩,
      _,p n,Match.history r₁ n,history_subset n,_,(h n).2.1,h n⟩
  intro i
  unfold Instructions at i
  obtain ⟨j,t,y,_,rfl⟩ := mem_prod.mp (mem_sep.mp i).1
  obtain ⟨n,rfl⟩ := omegaZ_cases t
  obtain ⟨P,_,v,u,b,_,e⟩ := (pair_filterPairs.mp i).2
  obtain rfl := Match.agree (Match.history r₁ n) v (isFunc_unique (play_isFunc r₁)) (history_subset n) u
  exact (seqZ_apply _ _ _).mpr (d.single (h n) e)

end
end CanonicalContinuum.Obstruction
