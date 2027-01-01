import Continuum.LowInterpret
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
local notation "KD" => rankIn K ε
open UniversalDet.Foundations UniversalDet.Comparison.Hull
def Selected (H M : Z) (φ : Form (Fin 2)) :=
  ∃ α : UniversalDet.Ord, 0 < α ∧ ∃ A, Defines H φ α.toZFSet A ∧
    IsPayoff H α.toZFSet A ∧ Defined H α.toZFSet A ∧
    (WinnerIn H α.toZFSet A ↔ Scheme H) ∧ (Scheme H ↔ UniversalOD M)

theorem single (lang : Language) :
    ∃ φ : Form (Fin 2), ∀ {M K G : Z} {γ ε : UniversalDet.Ord},
      Ready M γ ε → (M : Set Z).Countable →
      Forcing.Generic M (conditions M γ.toZFSet ε.toZFSet) (reverse (conditions M γ.toZFSet ε.toZFSet)) G →
      ExtendibleIn M ε → Prefixes K M → Class M ZFSet.IsOrdinal K → Reuse.Reflects K ε →
      Search.Code.Describes lang (Star.hereditary (extension M G) γ.toZFSet) (Long.bare (rankIn K ε)) →
      Selected (Star.hereditary (extension M G) γ.toZFSet) M φ := by
  obtain ⟨φ,e⟩ := selection lang
  refine ⟨φ,?_⟩
  intro M K G γ ε w cnt gen d p k r c
  obtain ⟨α,l,a,A,s,t,z⟩ := e _ _ c r.2.1
  have m := p.model
  have h := cut_ord a
  have b := High.strong m d
  have x := view w gen b h
  have u : IsPayoff (Star.hereditary (extension M G) γ.toZFSet) α.toZFSet A := ⟨s.2.1,t.2⟩
  have y := x.of_od u s.payoff
  have defd := necessary w m cnt gen (High.big m.1 d) b
  have g : WinnerIn (Star.hereditary (extension M G) γ.toZFSet) α.toZFSet A → UniversalOD M := by
    intro v
    apply (p.exact_test k).mpr
    rcases z with j|j
    · exact (reflect_psi p.ground r).mp j
    have i := (rankIn_iff.mp a).1
    have f := (rankIn_iff.mp t.1).1
    have q := ((broken_iff p.ground i f).mp ((reflect_bad p.ground r a t.1).mp j)).2.2.2.2
    have old := (little_wins w m cnt gen b h (p.sub f)).2.1.mp v
    exact (q ((p.winner i f).mp old)).elim
  have j := fun (d : Scheme (Star.hereditary (extension M G) γ.toZFSet)) => d α s.1 l A y
  exact ⟨α,l,A,s,u,y,⟨defd ∘ g,j⟩,⟨g ∘ j,defd⟩⟩

end
end CanonicalContinuum.Low
