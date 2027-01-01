import Continuum.BranchClosed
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


def BelowContinuum (M I : Z) :=
  I ∈ M ∧ ¬ ∃ F ∈ M, IsFunc (space M omegaZ) I F ∧ CanonicalContinuum.Collapse.One (space M omegaZ) F

/-- The relation H is the internal family of traces. Its index set may
be arbitrary. No enumeration of classes of a universe is used. -/
def Covers (K D X I H : Z) :=
  ∀ x : Play (Letter K), playZ x ∈ X → Approaches D x → ∃ i ∈ I, pair i (playZ x) ∈ H

def hits (M I Y G H : Z) := filterPairs (prod (space M omegaZ) I)
  fun A i => ∃ y ∈ Y, pair A y ∈ G ∧ pair i y ∈ H

theorem hits_in (m : ModelsZF M) (a : I ∈ M) (b : Y ∈ M) (g : G ∈ M) (h : H ∈ M) :
    hits M I Y G H ∈ M := by
  let f := fun i : Fin 3 => some (some (some i))
  have e : Expressible (fun _ (v : Three (Fin 3) → Z) =>
      ∃ y ∈ v (f 0), pair (v (some none)) y ∈ v (f 1) ∧ pair (v none) y ∈ v (f 2)) := by
    firstOrder
  exact Long.filter_in m (m.product (m.power _ m.omega_mem) a) e (i := ![Y,G,H])
    (by intro i; fin_cases i; exact b; exact g; exact h) (fun _ _ _ => Iff.rfl)

theorem collision (m : ModelsZFC M) (p₀ : Copy M K G Y f₀) (a : BelowContinuum M I)
    (h : H ∈ M) (u : ∀ y ∈ Y, ∃ i ∈ I, pair i y ∈ H) :
    ∃ i ∈ I, ∃ x ∈ Y, ∃ y ∈ Y, x ≠ y ∧ pair i x ∈ H ∧ pair i y ∈ H := by
  have v := hits_in m.1 a.1 p₀.family p₀.graph h
  have t (A) (i : A ∈ re) : ∃ j ∈ I, pair A j ∈ hits M I Y G H := by
    obtain ⟨_,l,q⟩ := u _ (p₀.value i)
    exact ⟨_,l,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨i,l⟩,_,p₀.value i,p₀.at_bit A i,q⟩⟩
  obtain ⟨F,b,g,s⟩ := Omega.select m (m.1.power _ m.1.omega_mem) a.1 v t
  by_contra q
  apply a.2
  refine ⟨_,b,g,?_⟩
  intro A i B j w d e
  obtain ⟨r,x,x₀,x₁,x₂⟩ := pair_filterPairs.mp (s d)
  obtain ⟨_,y,y₀,y₁,y₂⟩ := pair_filterPairs.mp (s e)
  have z : x = y := Classical.byContradiction fun n =>
    q ⟨_,(pair_mem_prod.mp r).2,_,x₀,_,y₀,n,x₂,y₂⟩
  exact p₀.injective i j (playZ_injective
    ((p₀.unique i x₁).trans (z.trans (p₀.unique j y₁).symm)))

end
end CanonicalContinuum.Branches
