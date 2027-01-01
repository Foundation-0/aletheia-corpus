import Continuum.CommonSequence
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

open CanonicalContinuum.Stationary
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


def SoundAt (K F i : Z) := ∀ j ∈ i, ∀ x ∈ K, ∀ y ∈ K,
  pair j x ∈ F → pair i y ∈ F → x ∈ y

def RightTurn (V w o i : Z) := ∃ j ∈ w, ∃ z ∈ w, Doubling V w o j z ∧ Succ z i

def Forfeit (V w o K F : Z) :=
  ∃ i ∈ w, RightTurn V w o i ∧ ¬ SoundAt K F i ∧ ∀ j ∈ i, SoundAt K F j

def Part (w K F G : Z) :=
  IsFunc w K G ∧ (∀ i ∈ w, SoundAt K G i) ∧
    ∀ i ∈ w, ∀ x ∈ K, pair i x ∈ G → ∃ j ∈ w, pair j x ∈ F

def Detect (V w o J K F : Z) := Forfeit V w o K F ∨
  (∀ i ∈ w, SoundAt K F i) ∧ ∃ G ∈ V, (∀ p ∈ J, Entry V p G) ∧ Part w K F G

def game (V J K : Z) := (sequences V K).sep (Detect V omegaZ (natZ 0) J K)

theorem detect_code (w o j k f : ι) :
    Expressible (fun V v => Detect V (v w) (v o) (v j) (v k) (v f)) := by
  unfold Detect
  apply Expressible.disj
  · unfold Forfeit RightTurn Doubling Succ SoundAt; firstOrder
  apply Expressible.conj
  · unfold SoundAt; firstOrder
  apply Expressible.bound
  apply Expressible.conj
  · apply Expressible.boundedAll
    apply entry_code
  unfold Part SoundAt; firstOrder

theorem rank_def (m : ModelsZF V) (l : A₀ ∈ V) : Def V ZFSet.IsOrdinal (rankIn V α) := by
  apply Def.by_unique m (m.rank_mem l)
    (Limit.Hierarchy.code_value (some (0 : Fin 1)) none) (fun _ => A₀)
    (fun _ => parameter l (isOrdinal_toZFSet _))
  exact fun _ i => Limit.Hierarchy.value_iff m l i

theorem sequences_def (m : ModelsZF V) (k : Λ ∈ V) : Def V ZFSet.IsOrdinal (sequences V Λ) := by
  have a : Def V ZFSet.IsOrdinal omegaZ := parameter m.omega_mem (isOrdinal_toZFSet _)
  have b : Def V ZFSet.IsOrdinal Λ := parameter k (isOrdinal_toZFSet _)
  have t := (a.product b m).power m
  have e : Expressible (fun _ (v : Option (Fin 3) → Z) =>
    v none ∈ v (some 0) ∧ IsFunc (v (some 1)) (v (some 2)) (v none)) := by firstOrder
  exact Def.by_members m (sequences_in m k) e ![space V (prod omegaZ Λ),omegaZ,Λ]
    (by intro i; fin_cases i; exact t; exact a; exact b) (fun _ _ => mem_sep.symm)

theorem game_def (m : ModelsZF V) (k : Λ ∈ V) (l : A₀ ∈ V) :
    IsPayoff V Λ (game V (rankIn V α) Λ) ∧ OD V (game V (rankIn V α) Λ) := by
  have t := sequences_def m k
  have e : Expressible (fun V (v : Option (Fin 5) → Z) =>
      v none ∈ v (some 0) ∧ Detect V (v (some 1)) (v (some 2)) (v (some 3)) (v (some 4)) (v none)) :=
    (Expressible.member _ _).conj (detect_code _ _ _ _ _)
  have d : Def V ZFSet.IsOrdinal (game V (rankIn V α) Λ) := by
    apply Def.subsets m t (show game V (rankIn V α) Λ ⊆ sequences V Λ from sep_subset)
      e ![sequences V Λ,omegaZ,natZ 0,rankIn V α,Λ]
    · intro i; fin_cases i
      · exact t
      · exact parameter m.omega_mem (isOrdinal_toZFSet _)
      · exact parameter (natZ_mem m 0) ((isOrdinal_toZFSet Ordinal.omega0).mem (natZ_in_omega 0))
      · exact rank_def m l
      exact parameter k (isOrdinal_toZFSet _)
    exact fun _ _ => mem_sep.symm
  exact ⟨⟨d.1,fun _ h => isFunc_iff_play.mp (mem_sep.mp (mem_sep.mp h).1).2⟩,od_iff.mpr d⟩

end
end CanonicalContinuum.Obstruction
