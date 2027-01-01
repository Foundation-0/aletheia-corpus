import Continuum.LowDomain
namespace CanonicalContinuum.Low
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing
open CanonicalContinuum.Definition
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ : UniversalDet.Ord} {ι : Type} {seat : Seat}
variable {x₁ x₂ : Play (Letter X)}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Γ" => γ.toZFSet
local notation "A₀" => α.toZFSet
local notation "Ω₀" => Ordinal.omega0
local notation "V₁" => extension M G
open UniversalDet.OrdinalDefinition UniversalDet.Foundations.Levy
variable {C Q Z₁ Z₂ H₁ H₂ c d f h i₁ i₂ i₃ i₄ j₁ j₂ j₃ j₄ : Z}
open CanonicalContinuum.Referee
variable {v q l m₁ b₁ p₁ : Z}

open UniversalDet.Columns UniversalDet.Search.Code.Collapse CanonicalContinuum.Matrix
variable {g ε₀ a b c p : Z} {ε τ : UniversalDet.Ord}
local notation "E₀" => ε.toZFSet
local notation "P₀" => conditions M Γ E₀
local notation "R₀" => reverse P₀
variable (w : Ready M γ ε)

open CanonicalContinuum.Coding (Short PowerBound small_ordinal)
open UniversalDet.Search.Code.Small
local notation "HH" => Star.hereditary V₁ Γ
structure View (H V X : Z) : Prop where
  model : ModelsZF V
  trans : H.IsTransitive
  sub : H ⊆ V
  alphabet : X ∈ H
  plays : sequences V X ∈ H
  finite : Positions V X ∈ H
  payoffs : ∀ A, IsPayoff V X A → A ∈ H
  strategies : ∀ s : Strategy (Letter X), strategyZ s ∈ V → strategyZ s ∈ H

namespace View
variable (view : View H V X)
include view

theorem plays_eq : sequences H X = sequences V X := by
  ext z
  change z ∈ ((prod omegaZ X).powerset ∩ H).sep (IsFunc omegaZ X) ↔
    z ∈ ((prod omegaZ X).powerset ∩ V).sep (IsFunc omegaZ X)
  rw [mem_sep,mem_sep,mem_inter,mem_inter]
  exact ⟨fun h => ⟨⟨h.1.1,view.sub h.1.2⟩,h.2⟩,fun h =>
    ⟨⟨h.1.1,view.trans _ view.plays (mem_sep.mpr ⟨mem_inter.mpr h.1,h.2⟩)⟩,h.2⟩⟩

theorem play_iff (x : Play (Letter X)) : playZ x ∈ H ↔ playZ x ∈ V :=
  ⟨fun a => view.sub a,fun a => view.trans _ view.plays (all_sequences x a)⟩

theorem payoff_iff : IsPayoff H X A ↔ IsPayoff V X A :=
  ⟨fun h => ⟨view.sub h.1,h.2⟩,fun h => ⟨view.payoffs _ h,h.2⟩⟩

theorem wins : Wins H X A seat ↔ Wins V X A seat := by
  constructor
  · rintro ⟨s,k,w⟩
    exact ⟨s,view.sub k,fun x v => w x ((view.play_iff x).mpr v)⟩
  rintro ⟨s,k,w⟩
  exact ⟨s,view.strategies s k,fun x v => w x (view.sub v)⟩

theorem determined : WinnerIn H X A ↔ WinnerIn V X A :=
  or_congr (view.wins (seat := .first)) (view.wins (seat := .second))

end View

include w

theorem view (gen : Forcing.Generic M P₀ R₀ G) (r : PowerBound M ε) (l : α < ε) :
    View HH V₁ A₀ := by
  have m := w.model
  have o := base w
  have v := o.zf gen
  have a := low m w.height l
  have sub := o.ground gen
  obtain ⟨T,h⟩ := domain m w.height (w.infinite.trans w.below) r l
  have z : OldPlays M V₁ := by
    intro X t x k
    refine old w gen w.infinite k ⟨?_,(play_isFunc x).2⟩
    intro u b
    obtain ⟨_,i,_,j,rfl⟩ := mem_prod.mp ((play_isFunc x).1 b)
    exact pair_mem_prod.mpr ⟨i,m.trans _ t j⟩
  have y := seq_eq m v sub z a
  have e := pos_eq m v sub a
  have inside {x : Z} (k : x ∈ V₁) (d : x ⊆ T) := h.stage.contains w gen k d
  refine ⟨v,Star.hereditary_trans v,fun _ k => (mem_sep.mp k).1,inside (sub a) h.moves,
    inside (sequences_in v (sub a)) (y.symm ▸ h.plays),inside (positions_in v (sub a)) (e.symm ▸ h.histories),
    fun A k => inside k.1 ?_,fun s k => inside k ?_⟩
  · intro x u
    have j := pay_sub v k u
    rw [y] at j
    exact h.plays j
  intro x u
  obtain ⟨t,rfl⟩ := mem_range.mp u
  exact h.answers (pair_mem_prod.mpr ⟨position m a t,(s t).property⟩)

end
end CanonicalContinuum.Low
