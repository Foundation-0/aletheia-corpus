import Continuum.OwnImages
namespace CanonicalContinuum.OwnMoves
open ZFSet UniversalDet UniversalDet.Forcing UniversalDet.Iteration UniversalDet.Search.Code
open UniversalDet.Companion UniversalDet.Limit.Packing UniversalDet.Foundations
open UniversalDet.OrdinalDefinition UniversalDet.Search.Code.Small
open CanonicalContinuum.Definition CanonicalContinuum.Matrix CanonicalContinuum.Long
noncomputable section
variable {M N V D K B W X A S P R G H L F I T U Y E J C Q x y z p q r s t a b i j k u : Z}
variable {α β κ η ν γ δ ε ρ τ : UniversalDet.Ord} {ι : Type} {n : ℕ} {π : Z → Prop}
local notation "Λ" => κ.toZFSet
local notation "Δ" => η.toZFSet
local notation "Ω₀" => Ordinal.omega0
open CanonicalContinuum.Obstruction UniversalDet.ClubGame
variable {seat : Seat} {n l h : ℕ} {x₁ x₂ : Play (Letter K)} {σ₁ σ₂ : Strategy (Letter K)}
variable {s₁ : Strategy (Letter κ.toZFSet)} {p₁ p₂ : Play (Letter κ.toZFSet)}
local notation "w₀" => omegaZ
local notation "o₀" => natZ 0
local notation "H₀" => Positions M K
local notation "U₀" => sequences M K
variable {b₀ : List (Letter K)} {d₀ : List (Letter κ.toZFSet)}
variable {i₀ : Seat} {w : Z}
variable {D₁ : Z → Z → Prop}

def strategies (M K : Z) :=
  (space M (prod (Positions M K) K)).sep (IsFunc (Positions M K) K)

theorem strategy_code (m : ModelsZF M) (k : K ∈ M) (o : K.IsOrdinal) :
    OD M (strategies M K) := by
  have a := od_iff.mp (HOD.od (positions_hod m k o))
  have b := parameter k (T := IsOrdinal) o
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      IsFunc (v (some 0)) (v (some 1)) (v none)) := by firstOrder
  apply od_iff.mpr
  apply Def.subsets m ((a.product b m).power m) (by unfold strategies; exact sep_subset) e
    ![H₀,K] (by intro i; fin_cases i; exact a; exact b)
  intro y i
  change IsFunc H₀ K y ↔ _
  unfold strategies
  rw [mem_sep]
  exact ⟨fun h => ⟨mem_inter.mpr ⟨mem_powerset.mpr h.1,i⟩,h⟩,And.right⟩

theorem strategies_iff (m : ModelsZF M) (k : K ∈ M) :
    S ∈ strategies M K ↔ S ∈ M ∧ ∃ σ : Strategy (Letter K), strategyZ σ = S := by
  unfold strategies
  rw [mem_sep]
  constructor
  · rintro ⟨h,b,f⟩
    choose g u j using fun l => show ∃ y, pair (posZ l) y ∈ S ∧ ∀ z, pair (posZ l) z ∈ S → z = y from f _ (position m k l)
    let σ : Strategy (Letter K) := fun l => ⟨_,(pair_mem_prod.mp (b (u l))).2⟩
    refine ⟨(mem_inter.mp h).2,σ,?_⟩
    ext z
    constructor
    · intro i
      obtain ⟨l,rfl⟩ := mem_range.mp i
      exact u l
    intro i
    obtain ⟨_,p,_,_,rfl⟩ := mem_prod.mp (b i)
    obtain ⟨l,rfl⟩ := as_list p
    exact (strategyZ_at σ l _).mpr (j _ _ i).symm
  rintro ⟨h,σ,rfl⟩
  have b : strategyZ σ ⊆ prod H₀ K := by
    intro z i
    obtain ⟨l,rfl⟩ := mem_range.mp i
    exact pair_mem_prod.mpr ⟨position m k l,(σ l).property⟩
  refine ⟨mem_inter.mpr ⟨mem_powerset.mpr b,h⟩,b,?_⟩
  intro p i
  obtain ⟨l,rfl⟩ := as_list i
  exact ⟨_,(strategyZ_at σ l _).mpr rfl,fun _ g => ((strategyZ_at σ l _).mp g).symm⟩

end
end CanonicalContinuum.OwnMoves
