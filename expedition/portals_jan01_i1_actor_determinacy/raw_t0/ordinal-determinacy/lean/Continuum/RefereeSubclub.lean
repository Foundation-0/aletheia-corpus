import Continuum.RefereeCover
namespace CanonicalContinuum.RefereePlay
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u v : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type}
variable {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {f g : ℕ → Z}
variable {w : Weak.Program M K}
local notation "Λ" => κ.toZFSet
local notation "Δ" => δ.toZFSet
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "V₀" => Positions M B
local notation "b₀" => w.state
local notation "r₀" => w.rule
local notation "game" => OwnMoves.payoff

def CoversMaps (D W : Z) (κ : UniversalDet.Ord) :=
  ∀ F ∈ W, IsFunc κ.toZFSet κ.toZFSet F →
    ∃ H ∈ D, F ⊆ H ∧ Gap.Slim D κ.toZFSet κ.toZFSet H κ

theorem covered (k : Λ ∈ D) (v : Gap.UniformCover D W κ) : CoversMaps D W κ := by
  intro F a f
  exact v _ k _ k _ a f.1 (isFunc_iff.mp f).2.1

theorem subclub (d : ModelsZFC D) (b : Omega.Big D κ) (m : ModelsZF W) (k : Λ ∈ W)
    (v : CoversMaps D W κ) (c : Omega.Club W κ C) :
    ∃ Y, Omega.Club D κ Y ∧ Y ⊆ C := by
  obtain ⟨_,i,f,g⟩ := club_map m k c
  obtain ⟨H,h,s,t⟩ := v _ i f
  let R := filterPairs (prod Λ Λ) fun x z => x ∈ z ∧ ∀ y ∈ Λ, pair x y ∈ H → y ∈ z
  have e : Expressible (fun _ (v : Three (Fin 2) → Z) =>
      v (some none) ∈ v none ∧ ∀ y ∈ v (some (some (some 0))),
        pair (v (some none)) y ∈ v (some (some (some 1))) → y ∈ v none) := by firstOrder
  have r : R ∈ D := Long.filter_in d.1 (d.1.product b.card.1 b.card.1) e (i := ![Λ,H])
    (by intro n; fin_cases n; exact b.card.1; exact h) (fun _ _ _ => Iff.rfl)
  have hit (x) (j : x ∈ Λ) : ∃ y ∈ Λ, x ∈ y ∧ y ∈ C ∧ pair x y ∈ H := by
    obtain ⟨_,u,w⟩ := (isFunc_iff.mp f).2.2 _ j
    exact ⟨_,u,(g _ _ w).1,(g _ _ w).2,s w⟩
  have p (x) (j : x ∈ Λ) : ∃ z ∈ Λ, pair x z ∈ R := by
    obtain ⟨z,u,q⟩ := narrow_slots d.1 b t j
    obtain ⟨y,a,l,_,w⟩ := hit x j
    exact ⟨z,u,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨j,u⟩,
      ((isOrdinal_toZFSet _).mem u).mem_trans l (q _ a w),q⟩⟩
  have a := (uncountable_iff d.1 b.card.1 (b.limit d.1)).mpr (uncountable b)
  obtain ⟨Y,y,u⟩ := club_of_steps d b.card.1 a r p (fun _ _ _ _ j => (pair_filterPairs.mp j).2.1)
  refine ⟨Y,y,?_⟩
  intro z j
  obtain ⟨l,o⟩ := u z j
  apply ((Omega.closed_iff c.mem).mpr c).2.2 z (y.sub j) l
  intro x i
  obtain ⟨v,vz,_,w,xv,q⟩ := o x i
  obtain ⟨_,a,l,t,g⟩ := hit _ ((isOrdinal_toZFSet _).isTransitive _ (y.sub j) vz)
  exact ⟨_,((isOrdinal_toZFSet _).mem (y.sub j)).isTransitive _ w
    ((pair_filterPairs.mp q).2.2 _ a g),((isOrdinal_toZFSet _).mem a).mem_trans xv l,t⟩

end
end CanonicalContinuum.RefereePlay
