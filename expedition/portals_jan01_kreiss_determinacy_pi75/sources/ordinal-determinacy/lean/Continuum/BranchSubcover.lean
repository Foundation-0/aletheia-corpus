import Continuum.BranchUniform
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


def Subcover (M Y G U : Z) (n : ℕ) (A : Z) :=
  ∃ T ∈ M, T ⊆ U ∧ Set.Finite (T : Set Z) ∧
    ∀ B ∈ space M omegaZ, Agree A B n → ∀ y ∈ Y, pair B y ∈ G → ∃ V ∈ T, y ∈ V

theorem subcover (m : ModelsZF M) (u : U ∈ M) (v : ∀ A ∈ re, GoodAt re Y G U (natZ n) A)
    (a : A ∈ re) (l : h ≤ n) : Subcover M Y G U h A := by
  induction l using Nat.decreasingInduction generalizing A with
  | self =>
    obtain ⟨V,i,e⟩ := v _ a
    refine ⟨_,m.sing (m.trans _ u i),fun _ p => (mem_singleton.mp p).symm ▸ i,?_,?_⟩
    · rw [ZFSet.coe_singleton]; exact Set.finite_singleton _
    exact fun _ j t _ b q => ⟨_,mem_singleton.mpr rfl,e _ j (links_iff.mpr t) _ b q⟩
  | of_succ h _ ih =>
    obtain ⟨B,b,C,c,_,_,_,w⟩ := two_children m a h
    obtain ⟨E,e,j,k,f⟩ := ih b
    obtain ⟨D,d,s,p,g⟩ := ih c
    refine ⟨_,m.un e d,fun _ u => (mem_union.mp u).elim (fun l => j l) (fun l => s l),?_,?_⟩
    · rw [ZFSet.coe_union]; exact k.union p
    intro t r x y l q
    rcases w _ x with z|z
    · obtain ⟨_,o,i⟩ := f _ r z _ l q
      exact ⟨_,mem_union.mpr (.inl o),i⟩
    obtain ⟨_,o,i⟩ := g _ r z _ l q
    exact ⟨_,mem_union.mpr (.inr o),i⟩

namespace Copy
variable (p₀ : Copy M K G Y f₀)
include p₀

theorem value (a : A ∈ re) : playZ (f₀ A) ∈ Y :=
  (pair_mem_prod.mp (p₀.function.1 (p₀.at_bit _ a))).2

theorem unique (a : A ∈ re) (q : pair A y ∈ G) : playZ (f₀ A) = y :=
  isFunc_unique p₀.function (p₀.at_bit _ a) q

theorem injective (a : A ∈ re) (b : B ∈ re) (q : f₀ A = f₀ B) : A = B := by
  ext i
  by_cases h : i ∈ omegaZ
  · obtain ⟨n,rfl⟩ := omegaZ_cases h
    exact (p₀.agreement A a B b (n+1)).mpr (fun i _ => congrFun q _) n (by omega)
  exact iff_of_false (fun r => h ((in_space.mp a).1 r)) (fun r => h ((in_space.mp b).1 r))

end Copy

end
end CanonicalContinuum.Branches
