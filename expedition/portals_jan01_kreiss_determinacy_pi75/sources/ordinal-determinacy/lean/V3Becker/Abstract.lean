import V3Main.Combined
namespace V3Becker
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
open CanonicalContinuum CanonicalContinuum.Labels
open UniversalDet.Measure UniversalDet.TA UniversalDet.Boundary V3Reflection
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "W₀" => omegaZ
local notation "Ω₀" => Ordinal.omega0
local notation "Λ" => κ.toZFSet
local notation "T₀" => Fixed M x

namespace Blocks
open Literature Literature.Game Literature.RankBound
open Boundary.ChoiceGame Stronger.Cone Classical
variable {M₀ S₀ B₀ Z₀ : Z} {r₁ r₂ : Seat} {P₀ : ℕ → Z}
set_option maxHeartbeats 1600000
variable {Ω : Cardinal.{0}}
local notation "I∞" => V3Invariant.I W ∅

/-- The positive, forcing-invariant and strict assertions in the F4 abstract,
on exactly the witnesses in Joint. -/
theorem abstract_positive (j₀ : Integration.Joint Ω D K W) :
    ModelsZFC I∞ ∧ I∞ ⊆ HOD D ∧ HOD D ⊆ D ∧ I∞ ⊆ D ∧
      (∀ x ∈ W, x.IsOrdinal → x ∈ I∞) ∧
      (∀ ⦃X⦄, Geology.Ground W X → I∞ = V3Invariant.I X ∅) ∧
      I∞ ⊂ V3Invariant.Ghod W ∧
      ∀ ⦃κ : UniversalDet.Ord⦄, Omega.Big W κ → V3Invariant.IsRamsey I∞ κ := by
  have v := Validation.self j₀.zfc
  have y := V3Invariant.on_pair j₀ v
  have z : IsPayoff (V3Invariant.J W) V3Invariant.Two ∅ :=
    ⟨y.canonical_zf.empty,fun _ e => (notMem_empty _ e).elim⟩
  obtain ⟨m,s,a,_⟩ := y.inner z
  have r : D = V3Invariant.J W := j₀.identity
  rw [y.empty,← r] at s
  have h : HOD D ⊆ D := fun _ e => (HOD.od e).1
  exact ⟨m,s,h,fun _ e => h (s e),a,
    fun _ e => V3Invariant.I.eq y.model y.canonical_ta z e (y.model.empty_interpretation e),
    V3Main.strict_on_pair j₀ v,fun _ e => (y.ramsey z e).2⟩

end Blocks
end
end V3Becker
