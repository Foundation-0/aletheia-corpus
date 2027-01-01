import Continuum.BranchAll
namespace CanonicalContinuum.Branches
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Search.Code.Small UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open CanonicalContinuum.Matrix CanonicalContinuum.Long CanonicalContinuum.Definition
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ c : Play (Letter K)} {σ : Strategy (Letter K)}
variable {f g : ℕ → ℕ} {d : Bool}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "o₁" => natZ 1
local notation "re" => space M omegaZ
variable {f₀ : Z → Play (Letter K)}
local notation "ww" => space M omegaZ
local notation "s₁" => natZ 1


theorem countable_cover (m : ModelsZFC M) (k : Λ ∈ M) (l : Order.IsSuccLimit κ)
    (r : ¬ Omega.CofOmega M κ) (x : X ∈ M) (a : MeetsClubs M X κ)
    (p : ∀ E, Omega.Club M κ E → ∃ δ < κ, δ.toZFSet ∈ E ∧ Omega.CofOmega M δ ∧
      ∃ S ∈ M, IsFunc omegaZ (space M omegaZ) S ∧ ∃ H ∈ M, Covers Λ δ.toZFSet X omegaZ H ∧
        ∀ i ∈ omegaZ, ∃ N, ModelsZF N ∧ (∃ A, pair i A ∈ S ∧ A ∉ N) ∧
          ∀ y ∈ X, pair i y ∈ H → y ∈ N) :
    ¬ WinnerIn M Λ (OwnMoves.payoff M Λ X) := by
  apply stationary_cover m k l r x a
  intro E d
  obtain ⟨δ,j,i,t,_,s,v,_,h,b,q⟩ := p _ d
  exact ⟨δ,j,i,t,countable_failure m.1 s v h b q⟩

theorem note318 (m : ModelsZFC M) (u : UniversalOD M) (k : Λ ∈ M)
    (l : Order.IsSuccLimit κ) :
    OwnMoves.Result M κ ∧
    (¬ Omega.CofOmega M κ → ∀ X, OD M X → MeetsClubs M X κ →
      ∃ E, Omega.Club M κ E ∧ ∀ δ : UniversalDet.Ord, δ < κ → δ.toZFSet ∈ E →
        Omega.CofOmega M δ → ¬ Failure M Λ δ.toZFSet X ∧
          ∀ R ∈ M, R ⊆ omegaZ → ∃ G Y f, Copy M Λ G Y f ∧ AtLevel Λ δ.toZFSet X R Y ∧
            Compact M Λ Y ∧ Perfect M Λ Y) := by
  refine ⟨OwnMoves.result m u k l,?_⟩
  intro r X o a
  have b := OwnMoves.defined m.1 k o
  obtain ⟨E,e,h⟩ := perfect_family m k l r (od_iff.mp o).1 a (u _ k l.pos _ b.1 b.2)
  refine ⟨E,e,?_⟩
  intro δ v i q
  refine ⟨?_,h _ v i q⟩
  rintro ⟨R,j,s,_,t,_,g,w,p⟩
  obtain ⟨_,_,_,z,n,_,_⟩ := h δ v i q _ j s
  exact prevents m z n t g w p

end
end CanonicalContinuum.Branches
