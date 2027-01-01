import Continuum.OwnUnions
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

def arity (M I : Z) (n : ℕ) := (Positions M I).sep (IsFunc (natZ n) I)

theorem arity_in (m : ModelsZF M) (d : I ∈ M) (n : ℕ) : arity M I n ∈ M := by
  have e : Expressible (fun _ (v : Option (Fin 2) → Z) =>
      IsFunc (v (some 0)) (v (some 1)) (v none)) := by firstOrder
  exact e.sep m (positions_in m d) ![natZ n,I] (by intro i; fin_cases i; exact natZ_mem m _; exact d)

def AddAt (i z X Y : Z) :=
  pair i z ∈ Y ∧ (∀ t ∈ X, t ∈ Y) ∧ ∀ t ∈ Y, t = pair i z ∨ t ∈ X

theorem add_iff : AddAt i z X Y ↔ Y = insert (pair i z) X := by
  constructor
  · rintro ⟨a,b,c⟩
    ext t; rw [mem_insert_iff]
    exact ⟨c _,by rintro (rfl|u); exact a; exact b _ u⟩
  rintro rfl
  exact ⟨mem_insert_iff.mpr (.inl rfl),fun _ a => mem_insert_iff.mpr (.inr a),
    fun _ => mem_insert_iff.mp⟩

theorem SmallAt.insertions (s : SmallAt M K I) (m : ModelsZF M) (k : K ∈ M)
    (a : I ∈ M) (x : X ∈ M) (b : T ∈ M) (i : j ∈ M)
    (h : ∀ Y ∈ T, ∃ z ∈ I, AddAt j z X Y) : SmallAt M K T := by
  let F := filterPairs (prod I T) fun z Y => AddAt j z X Y
  let c := fun i : Fin 2 => some (some (some i))
  have e : Expressible (fun _ (v : Three (Fin 2) → Z) =>
      AddAt (v (c 0)) (v (some none)) (v (c 1)) (v none)) := by
    unfold AddAt; firstOrder
  have f : F ∈ M := Long.filter_in m (m.product a b) e (i := ![j,X])
    (by intro r; fin_cases r; exact i; exact x) (fun _ _ _ => Iff.rfl)
  apply s.transfer m k a b f
  · intro u y z p q
    exact (add_iff.mp (pair_filterPairs.mp p).2).trans (add_iff.mp (pair_filterPairs.mp q).2).symm
  intro y r
  obtain ⟨_,l,g⟩ := h _ r
  exact ⟨_,l,pair_filterPairs.mpr ⟨pair_mem_prod.mpr ⟨l,r⟩,g⟩⟩

theorem small_singleton (l : Limit.NoLast K) (x : Z) :
    SmallAt M K {x} := by
  intro F _ u
  by_cases v : ∃ a ∈ K, pair x a ∈ F
  · obtain ⟨_,i,g⟩ := v
    obtain ⟨_,b,r⟩ := l.2 _ i
    refine ⟨_,b,?_⟩
    intro S c x _ p
    obtain rfl := mem_singleton.mp c
    exact u g p ▸ r
  obtain ⟨_,i,_⟩ := l.1
  refine ⟨_,i,?_⟩
  intro S c x j p
  obtain rfl := mem_singleton.mp c
  exact (v ⟨_,j,p⟩).elim

end
end CanonicalContinuum.OwnMoves
