import V3Main.Words
namespace V3Main
noncomputable section
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Limit.Packing UniversalDet.MitchellChoice UniversalDet.Companion
open CanonicalContinuum CanonicalContinuum.Collapse CanonicalContinuum.Definition
variable {D W G M P R B C X A I J F S H K p q r x y z i j t k a b : Z}
variable {α β γ δ κ ε η : UniversalDet.Ord} {Ω : Cardinal.{0}}
local notation "Ω₀" => Ordinal.omega0

open CanonicalContinuum.Arithmetic CanonicalContinuum.Matrix CanonicalContinuum.Labels
open V3Reflection UniversalDet.OrdinalDefinition
variable {T Y c : Z}
open UniversalDet.Search.Code.Small CanonicalContinuum.Long
variable {L E U V q₀ : Z}
local notation "w₀" => omegaZ

open Tracks

open CanonicalContinuum.Gap CanonicalContinuum.Coding UniversalDet.Foundations.Levy

variable {P₁ P₂ : Z → Prop}

def Closed (M K F L : Z) := ∀ n ∈ w₀, ∀ p ∈ Positions M L, ∀ a ∈ K,
  pair (pair n p) a ∈ F → a ∈ L

structure Small (M K L : Z) : Prop where
  mem : L ∈ M
  sub : L ⊆ K
  omega : w₀ ⊆ L
  listed : Lists M w₀ L

def Club (M K : Z) (P₁ : Z → Prop) := ∃ F ∈ M, IsFunc (prod w₀ (Positions M K)) K F ∧
  ∀ L, Small M K L → Closed M K F L → P₁ L

theorem Club.mono (c : Club M K P₁) (h : ∀ L, Small M K L → P₁ L → P₂ L) : Club M K P₂ := by
  obtain ⟨F,f,u,d⟩ := c
  exact ⟨F,f,u,fun L a b => h _ a (d _ a b)⟩

theorem Small.onto (a : Small M K L) (m : ModelsZF M) :
    ∃ E ∈ M, Approx.Surjects w₀ L E := by
  obtain ⟨F,f,u,c⟩ := a.listed
  exact Columns.total m m.omega_mem a.mem ⟨_,a.omega (natZ_in_omega 0)⟩ f u c

end
end V3Main
