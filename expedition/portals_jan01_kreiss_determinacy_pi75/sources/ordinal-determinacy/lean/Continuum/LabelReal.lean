import Continuum.LabelEscape
namespace CanonicalContinuum.Labels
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

def Tagged (W F o p i A Y : Z) :=
  (∀ z ∈ Y, z ∈ W) ∧ ∀ z ∈ W, z ∈ Y ↔
    Referee.Number F z o i ∨ ∃ j ∈ A, Referee.Number F z p j

theorem tagged_code (w f o p i a y : ι) : Expressible (fun _ v =>
    Tagged (v w) (v f) (v o) (v p) (v i) (v a) (v y)) := by
  unfold Tagged
  apply Expressible.conj (by firstOrder)
  apply Expressible.boundedAll
  apply Expressible.iff (by firstOrder)
  apply Expressible.disj (Referee.number_expr _ _ _ _)
  apply Expressible.bounded
  apply Referee.number_expr

theorem tag_real (m : ModelsZF M) (f : F ∈ M) (a : i ∈ w₀) (h : A ∈ ℜ) :
    ∃ Y ∈ ℜ, Tagged w₀ F o₀ o₁ i A Y := by
  let Y := omegaZ.sep fun z => Referee.Number F z o₀ i ∨ ∃ j ∈ A, Referee.Number F z o₁ j
  let c := fun i : Fin 5 => some i
  have e : Expressible (fun _ (v : Option (Fin 5) → Z) =>
      Referee.Number (v (c 0)) (v none) (v (c 1)) (v (c 3)) ∨
      ∃ j ∈ v (c 4), Referee.Number (v (c 0)) (v none) (v (c 2)) j) := by
    apply Expressible.disj (Referee.number_expr _ _ _ _)
    apply Expressible.bounded
    apply Referee.number_expr
  have y : Y ∈ M := e.sep m m.omega_mem ![F,o₀,o₁,i,A] (by
    intro j; fin_cases j; exact f; exact natZ_mem m 0; exact natZ_mem m 1
    · exact m.trans _ m.omega_mem a
    exact (in_space.mp h).2)
  exact ⟨Y,in_space.mpr ⟨sep_subset,y⟩,fun _ v => sep_subset v,
    fun _ d => mem_sep.trans (and_iff_right d)⟩

theorem tag_read (f : Referee.Full w₀ F) (u : UniqueValues F)
    (a : Tagged w₀ F o₀ o₁ i A Y) (b : Tagged w₀ F o₀ o₁ j B Y)
    (h : i ∈ w₀) (v : A ⊆ w₀) : i = j ∧ A ⊆ B := by
  have l : o₀ ≠ o₁ := fun e => (by decide : 0 ≠ 1) (natZ_inj.mp e)
  constructor
  · obtain ⟨_,t,p⟩ := f _ (natZ_in_omega 0) _ h
    rcases (b.2 _ t).mp ((a.2 _ t).mpr (.inl p)) with q|⟨_,_,q⟩
    · exact (Referee.number_unique u p q).2
    exact (l (Referee.number_unique u p q).1).elim
  intro x k
  obtain ⟨_,t,p⟩ := f _ (natZ_in_omega 1) _ (v k)
  rcases (b.2 _ t).mp ((a.2 _ t).mpr (.inr ⟨_,k,p⟩)) with q|⟨_,z,q⟩
  · exact (l (Referee.number_unique u q p).1).elim
  exact (Referee.number_unique u q p).2 ▸ z

end
end CanonicalContinuum.Labels
