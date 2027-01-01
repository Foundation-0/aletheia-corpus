import Continuum.LowInterval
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

open UniversalDet.Foundations UniversalDet.Successor UniversalDet.Search.Code.Small
open CanonicalContinuum.Positions CanonicalContinuum.Algebras
open UniversalDet.Comparison.Hull

namespace Bridge
variable (h₀ : Bridge D H V)
include h₀
theorem promises (a : A ∈ D) (c : C ∈ H) :
    Promise H omegaZ A C C ↔ Promise V omegaZ A C C := by
  unfold Promise
  apply and_congr_right
  intro t
  apply and_congr_right
  intro _
  constructor
  · intro e f k r s
    have i := h₀.graph h₀.inner.omega_mem a k (fun _ j => j) (fun {_} => t _) r
    obtain ⟨u,b,p⟩ := e f i r s
    refine ⟨u,b,fun x _ => ⟨fun j => (p x (h₀.trans _ (h₀.trans _ c b) j)).mp j,?_⟩⟩
    rintro ⟨i,g,o,l,d,j⟩
    exact (p x (h₀.trans _ (h₀.trans _ c l) j)).mpr ⟨i,g,o,l,d,j⟩
  intro e f k r s
  obtain ⟨u,b,p⟩ := e f (h₀.sub k) r s
  exact ⟨u,b,fun x j => p x (h₀.sub j)⟩

theorem test_club (x : X ∈ D) (a : CountableIn V X ∈ D) (c : C ∈ H) :
    ClubCode.Club H omegaZ X C ↔ ClosedUnbounded V X C := by
  rw [← ClubCode.club h₀.outer (h₀.lift x) (h₀.sub c)]
  constructor
  · rintro ⟨_,v,s,p⟩
    obtain rfl := (h₀.samples x v).mp s
    exact ⟨_,h₀.lift a,ClubCode.space V X,(h₀.promises a c).mp p⟩
  rintro ⟨_,v,s,p⟩
  obtain rfl := ClubCode.unique h₀.outer v s
  exact ⟨_,h₀.up a,(h₀.samples x (h₀.up a)).mpr rfl,(h₀.promises a c).mpr p⟩

theorem test_contains (x : X ∈ D) (a : CountableIn V X ∈ D) :
    ClubCode.Contains H omegaZ X A ↔ OnClub V X A := by
  constructor
  · rintro ⟨C,c,k,s⟩
    exact ⟨_,(h₀.test_club x a c).mp k,fun {_} => s _⟩
  rintro ⟨C,c,s⟩
  have j := h₀.take a c.member c.domain
  exact ⟨_,j,(h₀.test_club x a j).mpr c,fun _ h => s h⟩


end Bridge

end
end CanonicalContinuum.Low
