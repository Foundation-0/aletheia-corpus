import Continuum.BranchLevel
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


def Links (A B i : Z) := ∀ j ∈ i, j ∈ A ↔ j ∈ B

theorem links_iff : Links A B (natZ n) ↔ Agree A B n := by
  refine ⟨fun h _ i => h _ (natZ_lt.mpr i),?_⟩
  intro h j i
  obtain ⟨_,q,rfl⟩ := natZ_cases i
  exact h _ q

theorem Agree.symm (h : Agree A B n) : Agree B A n := fun _ i => (h _ i).symm

theorem Agree.trans (p : Agree A B n) (q : Agree B C n) : Agree A C n :=
  fun _ i => (p _ i).trans (q _ i)

theorem Agree.shorter (p : Agree A B n) (h : l ≤ n) : Agree A B l :=
  fun _ i => p _ (i.trans_le h)

def GoodAt (T Y G U i A : Z) :=
  ∃ V ∈ U, ∀ B ∈ T, Links A B i → ∀ y ∈ Y, pair B y ∈ G → y ∈ V

def Bar (w T Y G U i A : Z) :=
  ∃ j ∈ w, ∀ B ∈ T, Links A B i → GoodAt T Y G U j B

def bad (M Y G U : Z) := (prod omegaZ (space M omegaZ)).sep fun p =>
  ∃ i ∈ omegaZ, ∃ A ∈ space M omegaZ, p = pair i A ∧ ¬ Bar omegaZ (space M omegaZ) Y G U i A

theorem bad_iff (a : A ∈ re) : pair (natZ n) A ∈ bad M Y G U ↔ ¬ Bar w₀ re Y G U (natZ n) A := by
  constructor
  · intro p
    obtain ⟨_,_,_,_,_,e,q⟩ := mem_sep.mp p
    obtain ⟨rfl,rfl⟩ := pair_inj.mp e
    exact q
  exact fun h => mem_sep.mpr ⟨pair_mem_prod.mpr ⟨natZ_in_omega _,a⟩,_,natZ_in_omega _,_,a,rfl,h⟩

theorem bad_in (m : ModelsZF M) (y : Y ∈ M) (g : G ∈ M) (u : U ∈ M) :
    bad M Y G U ∈ M := by
  let p := fun i : Fin 5 => some i
  have e : Expressible (fun _ (v : Option (Fin 5) → Z) =>
      ∃ i ∈ v (p 0), ∃ A ∈ v (p 1), v none = pair i A ∧
        ¬ Bar (v (p 0)) (v (p 1)) (v (p 2)) (v (p 3)) (v (p 4)) i A) := by
    unfold Bar GoodAt Links; firstOrder
  have r := m.power _ m.omega_mem
  exact e.sep m (m.product m.omega_mem r) ![omegaZ,re,Y,G,U]
    (by intro i; fin_cases i; exact m.omega_mem; exact r; exact y; exact g; exact u)

theorem GoodAt.mono (p : GoodAt T Y G U (natZ n) A) (v : n ≤ l) : GoodAt T Y G U (natZ l) A := by
  obtain ⟨_,i,q⟩ := p
  exact ⟨_,i,fun _ j h => q _ j (links_iff.mpr ((links_iff.mp h).shorter v))⟩

end
end CanonicalContinuum.Branches
