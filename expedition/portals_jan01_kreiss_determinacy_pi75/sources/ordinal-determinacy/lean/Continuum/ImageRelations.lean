import Continuum.ImageSquare
namespace CanonicalContinuum.Images
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.Search.Code.Small CanonicalContinuum.Matrix CanonicalContinuum.Long
open CanonicalContinuum.Obstruction CanonicalContinuum.OwnMoves UniversalDet.ClubGame
open UniversalDet.OrdinalDefinition CanonicalContinuum.Definition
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
local notation "I₀" => Parameters.hereditary M T
local notation "π" => Params T
local notation "ℜ" => space M omegaZ
local notation "Γ" => Parameters.realSets M
local notation "o₁" => natZ 1
open UniversalDet.Approx
local notation "Θ" => γ.toZFSet

theorem Theta.large (b : Theta M γ) (m : ModelsZF M) : Ordinal.omega0 < γ := by
  by_contra! l
  exact b.fails ((Lists.idle m m.omega_mem).adjust (omega_sub m) (sub l))

theorem Theta.limit (b : Theta M γ) (m : ModelsZF M) : Order.IsSuccLimit γ := by
  apply (Limit.noLast_iff _).mp
  refine ⟨⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr (b.large m),rfl⟩,?_⟩
  intro y j
  by_contra h
  have a := m.trans _ b.member j
  apply b.fails
  apply ((reals_label m).adjoin a a (b.below y j)).adjust (fun _ i => i)
  intro x t
  rcases ((isOrdinal_toZFSet _).mem t).mem_trichotomous ((isOrdinal_toZFSet _).mem j)
    with p|rfl|p
  · exact mem_insert_of_mem _ p
  · exact mem_insert _ _
  exact (h ⟨_,t,p⟩).elim

theorem binary_rel (m : ModelsZF M) (a : A ∈ M) (l : A ⊆ prod ℜ ℜ) :
    Def M (Params (Labels.Ext M x)) A := by
  obtain ⟨G,d,u,p⟩ := real_square m
  let Y := (space M omegaZ).sep fun r => ∃ z ∈ A, pair r z ∈ G
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ z ∈ v (some 0), pair (v none) z ∈ v (some 1)) := by firstOrder
  have t : Y ∈ M := e.sep m (Collapse.reals_mem m) ![A,G]
    (by intro j; fin_cases j; exact a; exact d.1)
  have i : Y ∈ Γ := in_space.mpr ⟨sep_subset,t⟩
  have q : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      ∃ r ∈ v (some 0), pair r (v none) ∈ v (some 1)) := by firstOrder
  refine Def.by_members m a q ![Y,G] ?_ ?_
  · intro j; fin_cases j
    · exact parameter t (.inr (mem_insert_of_mem _ i))
    exact d.enlarge (fun _ h => .inl h)
  intro z _
  change (∃ r ∈ Y, pair r z ∈ G) ↔ z ∈ A
  constructor
  · rintro ⟨r,b,h⟩
    obtain ⟨_,_,c,g⟩ := mem_sep.mp b
    exact u g h ▸ c
  intro b
  obtain ⟨_,j,h⟩ := p _ (l b)
  exact ⟨_,mem_sep.mpr ⟨j,_,b,h⟩,h⟩

end
end CanonicalContinuum.Images
