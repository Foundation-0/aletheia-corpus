import Continuum.BranchSubcover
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


/-- A cover by neighborhoods in the subspace topology. Other members of
the cover need not be open. Membership and the cover are internal. -/
def Neighborhoods (K Y U : Z) :=
  ∀ x : Play (Letter K), playZ x ∈ Y → ∃ n : ℕ, ∃ V ∈ U,
    ∀ y : Play (Letter K), playZ y ∈ Y → Initial x y n → playZ y ∈ V

def Compact (M K Y : Z) :=
  ∀ U ∈ M, Neighborhoods K Y U →
    ∃ T ∈ M, T ⊆ U ∧ Set.Finite (T : Set Z) ∧ ∀ x ∈ Y, ∃ V ∈ T, x ∈ V

def Closed (M K Y : Z) :=
  ∀ x : Play (Letter K), playZ x ∈ M →
    (∀ n, ∃ y : Play (Letter K), playZ y ∈ Y ∧ Initial x y n) → playZ x ∈ Y

def Perfect (M K Y : Z) :=
  Y.Nonempty ∧ Closed M K Y ∧ ∀ x : Play (Letter K), playZ x ∈ Y → ∀ n,
    ∃ y : Play (Letter K), playZ y ∈ Y ∧ x ≠ y ∧ Initial x y n

namespace Copy
variable (p₀ : Copy M K G Y f₀)
include p₀

theorem uniform_cover (m : ModelsZFC M) (u : U ∈ M) (v : Neighborhoods K Y U) :
    ∃ n : ℕ, ∀ A ∈ re, GoodAt re Y G U (natZ n) A := by
  apply uniform m p₀.family p₀.graph u
  intro A a
  obtain ⟨n,V,i,t⟩ := v _ (p₀.value a)
  refine ⟨n,V,i,?_⟩
  intro B b h z _ q
  have l := (p₀.agreement A a B b n).mp (links_iff.mp h)
  rw [← p₀.unique b q]
  exact t _ (p₀.value b) (fun j k => l j (by omega))

theorem compact (m : ModelsZFC M) : Compact M K Y := by
  intro U u v
  obtain ⟨n,h⟩ := p₀.uniform_cover m u v
  have e : ∅ ∈ re := in_space.mpr ⟨fun _ j => (notMem_empty _ j).elim,m.1.empty⟩
  obtain ⟨_,r,t,l,g⟩ := subcover m.1 u h e (Nat.zero_le n)
  refine ⟨_,r,t,l,?_⟩
  intro z i
  obtain ⟨A,a,rfl⟩ := p₀.onto _ i
  exact g _ a (fun _ h => (Nat.not_lt_zero _ h).elim) _ i (p₀.at_bit _ a)

theorem no_isolated (i : playZ x₁ ∈ Y) (n : ℕ) :
    ∃ y : Play (Letter K), playZ y ∈ Y ∧ x₁ ≠ y ∧ Initial x₁ y n := by
  obtain ⟨A,a,e⟩ := p₀.onto _ i
  obtain rfl := playZ_injective e
  obtain ⟨B,b,C,c,q,w,p,_⟩ := two_children p₀.model a n
  by_cases t : A = B
  · have g := (p₀.agreement A a C c n).mp w
    exact ⟨_,p₀.value c,fun v => p (t.symm.trans (p₀.injective a c v)),fun i j => g i (by omega)⟩
  have g := (p₀.agreement A a B b n).mp q
  exact ⟨_,p₀.value b,fun v => t (p₀.injective a b v),fun i j => g i (by omega)⟩

end Copy

end
end CanonicalContinuum.Branches
