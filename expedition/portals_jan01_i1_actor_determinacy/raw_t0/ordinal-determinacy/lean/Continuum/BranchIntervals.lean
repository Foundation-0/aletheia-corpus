import Continuum.BranchCountable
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


def Interval (c : Play (Letter K)) (n : ℕ) (x : Z) :=
  ((c n).val = x ∨ (c n).val ∈ x) ∧ x ∈ (c (n+1)).val

def Sparse (c : Play (Letter K)) (Y : Z) (a : Letter K) :=
  ∀ x : Play (Letter K), playZ x ∈ Y → x 0 = a ∧
    ∀ n i j, Interval c n (x (i+1)).val → Interval c n (x (j+1)).val → i = j

theorem disjoint (o : K.IsOrdinal) (p : Increasing c) (l : n < h)
    (i : Interval c n x) (j : Interval c h x) : False := by
  have v : x ∈ (c h).val := by
    rcases lt_or_eq_of_le (Nat.succ_le_of_lt l) with a|a
    · exact (o.mem (c h).property).mem_trans i.2 (p _ _ a)
    rw [← a]; exact i.2
  rcases j.1 with e|e
  · exact mem_irrefl _ (e ▸ v)
  exact mem_asymm v e

theorem indices (o : K.IsOrdinal) (p : Increasing c) (v : Placed M K X c f x₁)
    (i : Interval c n (x₁ (l+1)).val) : n = f l := by
  have j : Interval c (f l) (x₁ (l+1)).val := ⟨.inr (v.above _),v.below _⟩
  rcases lt_trichotomy n (f l) with h|h|h
  · exact (disjoint o p h i j).elim
  · exact h
  exact (disjoint o p h j i).elim

theorem sparse (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal) (r : R ∈ M)
    (v : playZ c ∈ M) (w : WinsWith M K X .first σ)
    (b : Bounds M K {strategyZ σ} .first c) (g : Copy M K G Y (branch σ c R)) :
    Sparse c Y (σ []) := by
  intro x i
  obtain ⟨A,a,e⟩ := g.onto _ i
  obtain rfl := playZ_injective e
  have h := place_branch m k v w b r (in_space.mp a).2
  constructor
  · have u : Follows .first σ (followsInput σ c (path R A)) := against_first _ _
    exact u 0 rfl
  intro n i j t p
  exact (strict R A).injective
    ((indices o b.increasing h t).symm.trans (indices o b.increasing h p))

end
end CanonicalContinuum.Branches
