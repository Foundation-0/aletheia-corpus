import Continuum.BranchTail
namespace CanonicalContinuum.Branches
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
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

def Apart (x y : Play (Letter K)) := ∃ n : ℕ, ∀ i > n, ∀ j, x i ≠ y j

theorem off_diagonal (o : K.IsOrdinal) (h : Increasing c)
    (x : Placed M K X c (path R A) x₁) (y : Placed M K X c (path R B) x₂)
    (u : n < l) : (x₁ (n+1)).val ∈ (x₂ (l+1)).val :=
  x.less y o h (separate R A B u)

theorem away (o : K.IsOrdinal) (h : Increasing c)
    (x : Placed M K X c (path R A) x₁) (y : Placed M K X c (path R B) x₂)
    (p : ∀ j > n, x₁ (j+1) ≠ x₂ (j+1)) : Apart x₁ x₂ := by
  refine ⟨n+1,?_⟩
  rintro (_|i) t j
  · omega
  cases j with
  | zero =>
    intro a
    have u : (x₂ 0).val ∈ (c (path R A i)).val := by
      rcases Nat.eq_zero_or_pos (path R A i) with e|e
      · rw [e]; exact y.start
      exact (o.mem (c _).property).mem_trans y.start (h _ _ e)
    rw [← a] at u
    exact mem_asymm u (x.above i)
  | succ j =>
    rcases lt_trichotomy i j with e|e|e
    · have u := off_diagonal o h x y e
      intro a; rw [a] at u; exact mem_irrefl _ u
    · subst j; exact p i (by omega)
    have u := off_diagonal o h y x e
    intro a; rw [a] at u; exact mem_irrefl _ u

theorem Prior.recovers (p : Prior A B n) (o : K.IsOrdinal) (h : Increasing c)
    (x : Placed M K X c (path R A) x₁) (y : Placed M K X c (path R B) x₂) :
    SameTail R (comparison (playZ x₁) (playZ x₂)) ∧
    SameTail R (omegaZ \ comparison (playZ x₂) (playZ x₁)) ∧
    ∀ i > n, x₁ (i+1) ≠ x₂ (i+1) := by
  have d (i) (l : n < i) := p.oriented R l
  refine ⟨⟨n,?_⟩,⟨n,?_⟩,?_⟩
  · intro i l
    rw [comparison_iff]
    exact ⟨fun u => x.less y o h ((d i l).1.mpr u),
      fun u => not_not.mp fun q => mem_asymm u (y.less x o h ((d i l).2.mpr q))⟩
  · intro i l
    rw [mem_sdiff,comparison_iff,and_iff_right (natZ_in_omega _)]
    exact ⟨fun u => mem_asymm (x.less y o h ((d i l).1.mpr u)),
      fun u => not_not.mp fun q => u (y.less x o h ((d i l).2.mpr q))⟩
  intro i l a
  by_cases u : natZ i ∈ R
  · have v := x.less y o h ((d i l).1.mpr u)
    rw [a] at v; exact mem_irrefl _ v
  have v := y.less x o h ((d i l).2.mpr u)
  rw [a] at v; exact mem_irrefl _ v

end
end CanonicalContinuum.Branches
