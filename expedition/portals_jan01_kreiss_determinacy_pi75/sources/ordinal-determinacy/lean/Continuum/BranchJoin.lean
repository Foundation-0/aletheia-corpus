import Continuum.BranchTheorem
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


theorem omega_card (m : ModelsZF M) : CardinalIn M Ordinal.omega0 := by
  refine ⟨m.omega_mem,?_⟩
  rintro β h ⟨F,_,f,g⟩
  obtain ⟨n,e⟩ := omegaZ_cases (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
  rw [← e] at f g
  choose y a p using fun i : Fin n => (isFunc_iff.mp f).2.2 _ (natZ_lt.mpr i.isLt)
  have l := (Limit.noLast_iff _).mpr Ordinal.isSuccLimit_omega0
  obtain ⟨x,b,t⟩ := finite_top (isOrdinal_toZFSet _) l a
  obtain ⟨_,j,r⟩ := g _ b
  obtain ⟨i,z,rfl⟩ := natZ_cases j
  have u := isFunc_unique f (p ⟨i,z⟩) r
  exact mem_irrefl _ (u ▸ t ⟨i,z⟩)

theorem countable_below (m : ModelsZF M) : BelowContinuum M omegaZ := by
  refine ⟨m.omega_mem,?_⟩
  rintro ⟨F,f,g,w⟩
  exact CanonicalContinuum.Collapse.uncountable m
    (CanonicalContinuum.Collapse.reverse_list m (m.power _ m.omega_mem) m.omega_mem f g w)

def joined (M F S : Z) := omegaZ.sep fun z =>
  ∃ i ∈ omegaZ, ∃ j ∈ omegaZ, Referee.Number F z i j ∧
    ∃ A ∈ space M omegaZ, pair i A ∈ S ∧ j ∈ A

def component (F R i : Z) := omegaZ.sep fun j => ∃ z ∈ R, Referee.Number F z i j

theorem joined_in (m : ModelsZF M) (f : F ∈ M) (s : S ∈ M) : joined M F S ∈ re := by
  let p := fun i : Fin 4 => some i
  have e : Expressible (fun _ (v : Option (Fin 4) → Z) =>
      ∃ i ∈ v (p 0), ∃ j ∈ v (p 0), Referee.Number (v (p 1)) (v none) i j ∧
        ∃ A ∈ v (p 2), pair i A ∈ v (p 3) ∧ j ∈ A) := by
    apply Expressible.bounded
    apply Expressible.bounded
    apply Expressible.conj (Referee.number_expr _ _ _ _)
    firstOrder
  exact in_space.mpr ⟨sep_subset,e.sep m m.omega_mem ![omegaZ,F,re,S] (by
    intro i; fin_cases i; exact m.omega_mem; exact f; exact m.power _ m.omega_mem; exact s)⟩

theorem component_in (m : ModelsZF M) (f : F ∈ M) (r : R ∈ M) (a : i ∈ w₀) :
    component F R i ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 3) → Z) =>
      ∃ z ∈ v (some 0), Referee.Number (v (some 1)) z (v (some 2)) (v none)) := by
    apply Expressible.bounded
    apply Referee.number_expr
  exact e.sep m m.omega_mem ![R,F,i] (by intro j; fin_cases j; exact r; exact f; exact m.trans _ m.omega_mem a)

end
end CanonicalContinuum.Branches
