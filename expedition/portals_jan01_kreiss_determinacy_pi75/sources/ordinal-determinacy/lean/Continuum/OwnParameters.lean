import Continuum.OwnStrategies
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

theorem avoids_parameters (m : ModelsZFC M) (k : Λ ∈ M) (l : Order.IsSuccLimit κ)
    (w : WinsWith M Λ (old M Λ) .second s₁)
    (a : OD M T) (small : SmallAt M Λ T) (i : t ∈ T) :
    ¬ Def M (Params {t}) (strategyZ s₁) := by
  intro h
  obtain ⟨Y,b,g,s,r⟩ := image_bound m.1 k a small i h
    (strategy_code m.1 k (isOrdinal_toZFSet _)) ((strategies_iff m.1 k).mpr ⟨w.1,_,rfl⟩)
  exact evades ⟨m,k,isOrdinal_toZFSet _,(Limit.noLast_iff _).mpr l,(od_iff.mp b).1,
    fun _ j => ((strategies_iff m.1 k).mp (s j)).2,r⟩ b w g

theorem small_of_short (m : ModelsZF M) (o : Omega.Big M κ) (a : T ∈ M)
    (s : Coding.Short M κ T) : SmallAt M Λ T := by
  intro F i b
  obtain ⟨_,j,l⟩ := Low.image_bound m o a (Low.shorten s) i b
  exact ⟨_,Ordinal.toZFSet_mem_toZFSet_iff.mpr j,l⟩

theorem rank_table (m : ModelsZF M) (a : α.toZFSet ∈ M) :
    ∃ R ∈ M, IsFunc α.toZFSet (rankIn M α) R ∧
      ∀ i X, pair i X ∈ R ↔ ∃ β < α, i = β.toZFSet ∧ X = rankIn M β := by
  let H := rankIn M α
  let R := filterPairs (prod α.toZFSet H) (Limit.Hierarchy.Value M)
  have r : R ∈ M := (Parameters.pairs m (parameter a (isOrdinal_toZFSet _))
    (rank_def m a) (S := Limit.Hierarchy.Value M)
    (Pred.of_code m (Limit.Hierarchy.code_value none (some ())))).1
  have u : R ⊆ prod α.toZFSet H := by unfold R filterPairs; exact sep_subset
  have e (i X) : pair i X ∈ R ↔ ∃ β < α, i = β.toZFSet ∧ X = rankIn M β := by
    constructor
    · intro h
      obtain ⟨l,p⟩ := pair_mem_prod.mp (u h)
      obtain ⟨β,b,rfl⟩ := Ordinal.mem_toZFSet_iff.mp l
      exact ⟨β,b,rfl,(Limit.Hierarchy.value_iff m (m.trans _ a l)
        (rankIn_iff.mp p).1).mp (pair_filterPairs.mp h).2⟩
    rintro ⟨β,b,rfl,rfl⟩
    have p := Ordinal.toZFSet_mem_toZFSet_iff.mpr b
    have j := m.trans _ a p
    have t := m.rank_mem j
    exact pair_filterPairs.mpr ⟨pair_mem_prod.mpr
      ⟨p,rankIn_iff.mpr ⟨t,(rankIn_le _ _).trans_lt b⟩⟩,
      (Limit.Hierarchy.value_iff m j t).mpr rfl⟩
  refine ⟨_,r,⟨u,?_⟩,e⟩
  intro i h
  obtain ⟨β,b,rfl⟩ := Ordinal.mem_toZFSet_iff.mp h
  refine ⟨_,(e _ _).mpr ⟨β,b,rfl,rfl⟩,?_⟩
  intro X g
  obtain ⟨_,_,d,rfl⟩ := (e _ _).mp g
  rw [Ordinal.toZFSet_injective d]

end
end CanonicalContinuum.OwnMoves
