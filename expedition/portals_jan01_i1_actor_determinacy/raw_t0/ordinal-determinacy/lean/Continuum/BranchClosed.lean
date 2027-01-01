import Continuum.BranchCompact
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


def excluding (M Y X : Z) :=
  (space M Y).sep fun V => ∃ t ∈ X, ∀ y ∈ V, t ∉ y

theorem excluding_in (m : ModelsZF M) (y : Y ∈ M) (x : X ∈ M) :
    excluding M Y X ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 1) → Z) =>
      ∃ t ∈ v (some 0), ∀ y ∈ v none, t ∉ y) := by firstOrder
  exact e.sep m (m.power _ y) (fun _ => X) (fun _ => x)

theorem neighborhoods (m : ModelsZF M) (y : Y ∈ M) (a : playZ x₁ ∈ M)
    (q : playZ x₁ ∉ Y) : Neighborhoods K Y (excluding M Y (playZ x₁)) := by
  intro x i
  have t : ∃ j, x j ≠ x₁ j := by
    by_contra p
    have e : x = x₁ := funext fun j => Classical.byContradiction (fun h => p ⟨j,h⟩)
    exact q (e ▸ i)
  obtain ⟨j,p⟩ := t
  let z := pair (natZ j) (x₁ j).val
  have b : z ∈ playZ x₁ := (at_nat x₁ j).mpr rfl
  let V := Y.sep fun u => z ∉ u
  have e : Expressible (fun _ (v : Option (Fin 1) → Z) => v (some 0) ∉ v none) := by firstOrder
  have v : V ∈ M := e.sep m y (fun _ => z) (fun _ => m.trans _ a b)
  refine ⟨j+1,V,mem_sep.mpr ⟨in_space.mpr ⟨sep_subset,v⟩,_,b,
    fun _ g => (mem_sep.mp g).2⟩,?_⟩
  intro t l h
  exact mem_sep.mpr ⟨l,fun w => p ((h j (by omega)).trans (Subtype.ext ((at_nat t j).mp w)))⟩

namespace Copy
variable (p₀ : Copy M K G Y f₀)
include p₀

theorem closed (m : ModelsZFC M) : Closed M K Y := by
  intro x i d
  by_contra p
  obtain ⟨n,h⟩ := p₀.uniform_cover m (excluding_in m.1 p₀.family i)
    (neighborhoods m.1 p₀.family i p)
  have u (t : ℕ) : ∃ A ∈ re, Initial x (f₀ A) t := by
    obtain ⟨y,g,l⟩ := d t
    obtain ⟨A,a,b⟩ := p₀.onto _ g
    exact ⟨_,a,(playZ_injective b).symm ▸ l⟩
  obtain ⟨A,a,j⟩ := u (n+2)
  obtain ⟨_,v,t⟩ := h A a
  obtain ⟨_,_,b,z⟩ := mem_sep.mp v
  obtain ⟨l,rfl⟩ := mem_range.mp b
  obtain ⟨B,g,f⟩ := u (max (n+2) (l+1))
  have w : Initial (f₀ A) (f₀ B) (n+2) :=
    fun i p => (j i p).symm.trans (f i (by omega))
  have k := t B g (links_iff.mpr ((p₀.agreement A a B g n).mpr w)) _
    (p₀.value g) (p₀.at_bit B g)
  exact z _ k ((at_nat _ _).mpr (congrArg Subtype.val (f l (by omega)).symm))

theorem perfect (m : ModelsZFC M) : Perfect M K Y := by
  have e : ∅ ∈ re := in_space.mpr ⟨fun _ j => (notMem_empty _ j).elim,m.1.empty⟩
  exact ⟨⟨_,p₀.value e⟩,p₀.closed m,fun _ i => p₀.no_isolated i⟩

end Copy

end
end CanonicalContinuum.Branches
