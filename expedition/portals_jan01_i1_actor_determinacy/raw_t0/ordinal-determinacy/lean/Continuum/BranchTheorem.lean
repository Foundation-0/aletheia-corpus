import Continuum.BranchCover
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


def Obstructed (R X I H : Z) :=
  (∀ i ∈ I, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → pair i x ∈ H → pair i y ∈ H → ¬ Reads R x y) ∨
  (∀ i ∈ I, ∃ N, ModelsZF N ∧ R ∉ N ∧ ∀ x ∈ X, pair i x ∈ H → x ∈ N)

def Failure (M K D X : Z) :=
  ∃ R ∈ M, R ⊆ omegaZ ∧ ∃ I, BelowContinuum M I ∧ ∃ H ∈ M,
    Covers K D X I H ∧ Obstructed R X I H

theorem prevents (m : ModelsZFC M) (p₀ : Copy M K G Y f₀) (t : AtLevel K D X R Y)
    (a : BelowContinuum M I) (h : H ∈ M) (u : Covers K D X I H) :
    ¬ Obstructed R X I H := by
  have v (z) (j : z ∈ Y) : ∃ i ∈ I, pair i z ∈ H := by
    obtain ⟨_,rfl,w⟩ := t.level _ j
    exact u _ (t.sub j) w
  obtain ⟨i,b,x,j,y,d,e,q,w⟩ := collision m p₀ a h v
  rintro (o|o)
  · exact o i b _ (t.sub j) _ (t.sub d) e q w (t.compare _ j _ d e)
  obtain ⟨N,n,r,l⟩ := o _ b
  exact r (t.decode N n _ j _ d e (l _ (t.sub j) q) (l _ (t.sub d) w))

theorem perfect_family (m : ModelsZFC M) (k : Λ ∈ M) (l : Order.IsSuccLimit κ)
    (r : ¬ Omega.CofOmega M κ) (x : X ∈ M) (a : MeetsClubs M X κ)
    (w : WinnerIn M Λ (OwnMoves.payoff M Λ X)) :
    ∃ E, Omega.Club M κ E ∧ ∀ δ : UniversalDet.Ord, δ < κ → δ.toZFSet ∈ E →
      Omega.CofOmega M δ → ∀ R ∈ M, R ⊆ omegaZ →
        ∃ G Y f, Copy M Λ G Y f ∧ AtLevel Λ δ.toZFSet X R Y ∧
          Compact M Λ Y ∧ Perfect M Λ Y := by
  obtain ⟨_,e,p⟩ := every_level m k l r x a w
  refine ⟨_,e,?_⟩
  intro δ b d q R i t
  obtain ⟨_,_,_,g,u⟩ := p δ b d q R i t
  exact ⟨_,_,_,g,u,g.compact m,g.perfect m⟩

theorem stationary_cover (m : ModelsZFC M) (k : Λ ∈ M) (l : Order.IsSuccLimit κ)
    (r : ¬ Omega.CofOmega M κ) (x : X ∈ M) (a : MeetsClubs M X κ)
    (p : ∀ E, Omega.Club M κ E → ∃ δ < κ, δ.toZFSet ∈ E ∧ Omega.CofOmega M δ ∧
      Failure M Λ δ.toZFSet X) :
    ¬ WinnerIn M Λ (OwnMoves.payoff M Λ X) := by
  intro w
  obtain ⟨E,d,g⟩ := every_level m k l r x a w
  obtain ⟨δ,b,i,t,R,j,q,_,v,_,h,u,e⟩ := p _ d
  obtain ⟨_,_,_,c,z⟩ := g δ b i t R j q
  exact prevents m c z v h u e

end
end CanonicalContinuum.Branches
