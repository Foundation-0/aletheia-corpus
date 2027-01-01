import Continuum.ImageOmega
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

structure Theta (M : Z) (γ : UniversalDet.Ord) : Prop where
  member : γ.toZFSet ∈ M
  below : ∀ y ∈ γ.toZFSet, Lists M (space M omegaZ) y
  fails : ¬ Lists M (space M omegaZ) γ.toZFSet

def Row (K R H i G : Z) :=
  UniqueValues G ∧ ∃ y ∈ K, pair i y ∈ H ∧ ∀ x ∈ y, ∃ A ∈ R, pair A x ∈ G

theorem row_code (k r h i g : ι) :
    Expressible (fun _ v => Row (v k) (v r) (v h) (v i) (v g)) := by
  unfold Row
  apply Expressible.conj (Collapse.unique_expressible _)
  firstOrder

theorem rows (m : ModelsZF M) (d : Forcing.DC M) (b : Theta M γ)
    (h : H ∈ M) (f : IsFunc w₀ Θ H) :
    ∃ F ∈ M, IsFunc w₀ (space M (prod ℜ Θ)) F ∧
      ∀ i G, pair i G ∈ F → Row Θ ℜ H i G := by
  let X := space M (prod ℜ Θ)
  let E := filterPairs (prod w₀ X) (Row Θ ℜ H)
  let w := fun j : Fin 3 => some (some (some j))
  have r := Collapse.reals_mem m
  have v := m.product r b.member
  have l := m.power _ v
  have e : E ∈ M := Long.filter_in m (m.product m.omega_mem l)
    (row_code (w 0) (w 1) (w 2) (some none) none) (i := ![Θ,ℜ,H])
    (by intro j; fin_cases j; exact b.member; exact r; exact h) (fun _ _ _ => Iff.rfl)
  have t (i) (a : i ∈ w₀) : ∃ G ∈ X, pair i G ∈ E := by
    obtain ⟨y,j,p⟩ := (isFunc_iff.mp f).2.2 _ a
    obtain ⟨G,g,u,c⟩ := b.below _ j
    let D := (prod ℜ Θ).sep fun z => z ∈ G
    have q : Expressible (fun _ (v : Option (Fin 1) → Z) =>
        v none ∈ v (some 0)) := by firstOrder
    have z : D ∈ X := in_space.mpr ⟨sep_subset,q.sep m v (fun _ => G) (fun _ => g)⟩
    refine ⟨_,z,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨a,z⟩,
      fun _ _ _ s k => u (mem_sep.mp s).2 (mem_sep.mp k).2,_,j,p,?_⟩⟩
    intro x k
    obtain ⟨_,o,s⟩ := c _ k
    exact ⟨_,o,mem_sep.mpr ⟨pair_mem_prod.mpr ⟨o,(isOrdinal_toZFSet _).mem_trans k j⟩,s⟩⟩
  obtain ⟨F,o,p,q⟩ := count_choice m d l e t
  exact ⟨_,o,p,fun _ _ k => (pair_filterPairs.mp (q k)).2⟩

end
end CanonicalContinuum.Images
