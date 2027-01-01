import Continuum.ImageChoice
namespace CanonicalContinuum.Images
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {f g : ℕ → Z}
variable {w : Weak.Program M K}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "V₀" => Positions M B
local notation "b₀" => w.state
local notation "r₀" => w.rule
local notation "I₀" => Parameters.hereditary M T
local notation "π" => Params T
local notation "ℜ" => space M omegaZ
local notation "Γ" => Parameters.realSets M
local notation "o₁" => natZ 1
open UniversalDet.Approx
local notation "Θ" => γ.toZFSet

theorem omega_times_real (m : ModelsZF M) : Lists M ℜ (prod w₀ ℜ) := by
  obtain ⟨F,f,c⟩ := Referee.chart_exists m (Branches.omega_card m) le_rfl
  obtain ⟨v,u⟩ := Referee.chart_full m m.omega_mem c
  let G := filterPairs (prod ℜ (prod w₀ ℜ)) fun Y p =>
    ∃ i ∈ w₀, ∃ A ∈ ℜ, p = pair i A ∧ Labels.Tagged w₀ F o₀ o₁ i A Y
  let w := fun j : Fin 5 => some (some (some j))
  have e : Expressible (fun _ (r : Three (Fin 5) → Z) =>
      ∃ i ∈ r (w 0), ∃ A ∈ r (w 1), r none = pair i A ∧
      Labels.Tagged (r (w 0)) (r (w 2)) (r (w 3)) (r (w 4)) i A (r (some none))) := by
    apply Expressible.bounded
    apply Expressible.bounded
    apply Expressible.conj (by firstOrder)
    apply Labels.tagged_code
  have r := Collapse.reals_mem m
  have g : G ∈ M := Long.filter_in m (m.product r (m.product m.omega_mem r)) e
    (i := ![w₀,ℜ,F,o₀,o₁]) (by
      intro j; fin_cases j; exact m.omega_mem; exact r; exact f; exact natZ_mem m 0
      exact natZ_mem m 1) (fun _ _ _ => Iff.rfl)
  refine ⟨_,g,?_,?_⟩
  · intro _ _ _ h k
    obtain ⟨_,_,a,_,b,rfl,p⟩ := pair_filterPairs.mp h
    obtain ⟨_,_,l,_,d,rfl,q⟩ := pair_filterPairs.mp k
    obtain ⟨z,t⟩ := Labels.tag_read v u p q a (in_space.mp b).1
    exact pair_inj.mpr ⟨z,ZFSet.ext fun _ => ⟨fun i => t i,fun i =>
      (Labels.tag_read v u q p l (in_space.mp d).1).2 i⟩⟩
  intro p k
  obtain ⟨i,a,A,b,rfl⟩ := mem_prod.mp k
  obtain ⟨Y,l,t⟩ := Labels.tag_real m f a b
  exact ⟨_,l,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨l,k⟩,_,a,_,b,rfl,t⟩⟩

end
end CanonicalContinuum.Images
