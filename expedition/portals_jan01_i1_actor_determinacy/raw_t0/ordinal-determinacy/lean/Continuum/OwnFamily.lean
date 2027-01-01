import Continuum.OwnOld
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

/-- Boundedness of all partial assignments to a set of possible strategies.
This is the cofinality condition in a form independent of a cardinal notation. -/
def SmallAt (M K Y : Z) :=
  ∀ F ∈ M, UniqueValues F → ∃ z ∈ K, ∀ S ∈ Y, ∀ x ∈ K, pair S x ∈ F → x ∈ z

structure Family (M K Y : Z) : Prop where
  model : ModelsZFC M
  alphabet : K ∈ M
  ordinal : K.IsOrdinal
  limit : Limit.NoLast K
  set : Y ∈ M
  members : ∀ S ∈ Y, ∃ σ : Strategy (Letter K), strategyZ σ = S
  small : SmallAt M K Y

theorem single (m : ModelsZFC M) (k : Λ ∈ M) (l : Order.IsSuccLimit κ)
    (h : strategyZ s₁ ∈ M) : Family M Λ {strategyZ s₁} := by
  have f := (Limit.noLast_iff _).mpr l
  refine ⟨m,k,isOrdinal_toZFSet _,f,m.1.sing h,?_,?_⟩
  · intro S i
    exact ⟨_,(mem_singleton.mp i).symm⟩
  intro F _ u
  by_cases v : ∃ a ∈ Λ, pair (strategyZ s₁) a ∈ F
  · obtain ⟨a,i,g⟩ := v
    obtain ⟨z,b,r⟩ := f.2 _ i
    refine ⟨_,b,?_⟩
    intro S c x _ p
    obtain rfl := mem_singleton.mp c
    exact u g p ▸ r
  obtain ⟨_,i,_⟩ := f.1
  refine ⟨_,i,?_⟩
  intro S c x w p
  obtain rfl := mem_singleton.mp c
  exact (v ⟨_,w,p⟩).elim

def Mine (w R i : Z) := ∃ j ∈ w, pair j i ∈ R

theorem mine_iff : Mine w₀ (rounds seat) (natZ n) ↔ turn n = seat := by
  constructor
  · rintro ⟨_,a,h⟩
    obtain ⟨j,rfl⟩ := omegaZ_cases a
    rw [← natZ_inj.mp ((rounds_at _ _ _).mp h)]
    exact player_turn _ _
  exact fun h => ⟨_,natZ_in_omega _,(rounds_at _ _ _).mpr (congrArg natZ (turn_index h).symm)⟩

def Copies (w K R i B F : Z) :=
  ∀ j ∈ i, ¬ Mine w R j → ∀ x ∈ K, pair j x ∈ F → pair j x ∈ B

theorem copies_iff : Copies w₀ K (rounds seat) (natZ n) B (playZ x₁) ↔
    ∀ i < n, turn i ≠ seat → pair (natZ i) (x₁ i).val ∈ B := by
  constructor
  · exact fun h i j k => h _ (natZ_lt.mpr j) (mt mine_iff.mp k) _ (x₁ i).property
      ((at_nat _ i).mpr rfl)
  intro h j l r x _ v
  obtain ⟨i,y,rfl⟩ := natZ_cases l
  obtain rfl := (at_nat x₁ i).mp v
  exact h _ y (mt mine_iff.mpr r)

end
end CanonicalContinuum.OwnMoves
