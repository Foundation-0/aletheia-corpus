import Continuum.OwnFamily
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

def Answers (w K H U R i B S z : Z) := Mine w R i ∧
  ∃ F ∈ U, Acts w K H R S F ∧ Copies w K R i B F ∧ pair i z ∈ F

theorem answers_iff (m : ModelsZF M) (k : K ∈ M) :
    Answers w₀ K H₀ U₀ (rounds seat) (natZ n) B (strategyZ σ₁) z ↔
      turn n = seat ∧ ∃ x : Play (Letter K), playZ x ∈ M ∧ Follows seat σ₁ x ∧
        (∀ i < n, turn i ≠ seat → pair (natZ i) (x i).val ∈ B) ∧ (x n).val = z := by
  rw [Answers,mine_iff]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨_,u,p,j,e⟩
    obtain ⟨x,l,rfl⟩ := as_play u
    exact ⟨x,l,(acts_iff m k _ _ _).mp p,copies_iff.mp j,(at_nat x n).mp e⟩
  rintro ⟨x,i,h,q,e⟩
  exact ⟨_,all_sequences x i,(acts_iff m k _ _ _).mpr h,copies_iff.mpr q,(at_nat x n).mpr e⟩

def table (M K Y R i B : Z) := filterPairs (prod Y K)
  (Answers omegaZ K (Positions M K) (sequences M K) R i B)

namespace Family
variable (d : Family M K Y)
include d

theorem inside (seat : Seat) (n : ℕ) (l : List (Letter K)) :
    table M K Y (rounds seat) (natZ n) (posZ l) ∈ M := by
  let f := fun i : Fin 7 => some (some (some i))
  have e : Expressible (fun _ (v : Three (Fin 7) → Z) =>
      Answers (v (f 0)) (v (f 1)) (v (f 2)) (v (f 3)) (v (f 4)) (v (f 5))
        (v (f 6)) (v (some none)) (v none)) := by
    unfold Answers Acts Copies Mine
    firstOrder
  have m := d.model.1
  have k := d.alphabet
  apply Long.filter_in m (m.product d.set k) e (i := ![omegaZ,K,H₀,U₀,rounds seat,natZ n,posZ l])
  · intro i; fin_cases i
    · exact m.omega_mem
    · exact k
    · exact positions_in m k
    · exact sequences_in m k
    · exact rounds_mem m _
    · exact natZ_mem m _
    exact posZ_internal m k _
  exact fun _ _ _ => Iff.rfl

theorem unique : UniqueValues (table M K Y (rounds seat) (natZ n) (posZ b₀)) := by
  intro S x y a b
  obtain ⟨v,h⟩ := pair_filterPairs.mp a
  obtain ⟨σ,rfl⟩ := d.members _ (pair_mem_prod.mp v).1
  obtain ⟨l,u,_,p,j,rfl⟩ := (answers_iff d.model.1 d.alphabet).mp h
  obtain ⟨_,v,_,q,w,rfl⟩ := (answers_iff d.model.1 d.alphabet).mp (pair_filterPairs.mp b).2
  apply congrArg Subtype.val
  apply same_reply p q _ l
  intro i r s
  exact Subtype.ext (isFunc_unique (posZ_isFunc b₀) (j i r s) (w i r s))

theorem one_bound (seat : Seat) (n : ℕ) (b : List (Letter K)) :
    ∃ z ∈ K, ∀ σ : Strategy (Letter K), strategyZ σ ∈ Y →
      ∀ x : Play (Letter K), playZ x ∈ M → Follows seat σ x → turn n = seat →
        (∀ i < n, turn i ≠ seat → pair (natZ i) (x i).val ∈ posZ b) → (x n).val ∈ z := by
  obtain ⟨z,k,h⟩ := d.small _ (d.inside seat n b) d.unique
  refine ⟨_,k,?_⟩
  intro σ e x u p j v
  exact h _ e _ (x n).property (pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨e,(x n).property⟩,
    (answers_iff d.model.1 d.alphabet).mpr ⟨j,_,u,p,v,rfl⟩⟩)

end Family

end
end CanonicalContinuum.OwnMoves
